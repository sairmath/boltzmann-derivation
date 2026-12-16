module

public import Boltzmann.Estimates.Section15QuantitativeTreeNativeLegacy
public import Boltzmann.Molecule.ActualSplittingOperationTree

/-!
# Section 15 trees: the native cut tree as a legacy cutting sequence

Source: arXiv:2408.07818v3, Definition 8.10 and Definition 8.16 (printed pages
70 and 74): a cutting sequence acts on one component of the current molecule
at a time, and the components are kept in `≺cut` order, the free piece just
before the fixed remainder; page 178 ("first cut `Mℓ` as free, then cut it
using Proposition 15.1").

Given a base correspondence of the native source `N` with the atoms `T` of
the legacy molecule `M`, every native cut of the tree of Proposition 15.1 is
performed in `M` by the legacy cut of the same atoms, at the position of the
legacy component of the cut output.  `legacyCuts tree R i` lists these cuts
for a tree whose root realizes `(S, B)` and whose legacy component sits at
position `i`; atom-free nodes contribute no cut.  This module proves:

* the cuts are legal, in order, from any molecule with the legacy state of
  the root at position `i` (`legalCutList_legacyCuts`);
* they replace that component by `legacyLeaves tree R`, keeping everything
  before and after it in place (`foldl_legacyCuts`);
* `legacyLeaves tree R` are the legacy states of the realized leaves, the
  atom-free ones dropped by `optional`, in the leaf order of the tree
  (`legacyLeaves_eq_flatMap`).

`ofCutList` and `prependCuts` turn cut lists into operation trees; a cut list
runs as the corresponding fold of `cutAt`.

Nonclaims: no word, classification, count or estimate is produced here, and
nothing about Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.CutComponent

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## Cut lists as operation trees -/

namespace CutList

variable {M : RawIncidence} {V : Type}

/-- The cuts of a list, in order, followed by a continuation. -/
def prependCuts : List (ℕ × Finset M.Atom) → OperationTree M V → OperationTree M V
  | [], next => next
  | ia :: rest, next => OperationTree.cut ia.1 ia.2 (prependCuts rest next)

/-- A cutting sequence given by its list of cuts. -/
def ofCutList (L : List (ℕ × Finset M.Atom)) : OperationTree M V :=
  prependCuts L OperationTree.leaf

/-- The branch through the prepended cuts. -/
def prependBranch : (L : List (ℕ × Finset M.Atom)) → {next : OperationTree M V} →
    OperationTree.Branch next → OperationTree.Branch (prependCuts L next)
  | [], _, b => b
  | _ :: rest, _, b => OperationTree.Branch.cut (prependBranch rest b)

theorem prependCuts_isCuttingSequence (L : List (ℕ × Finset M.Atom))
    {next : OperationTree M V} (hnext : next.IsCuttingSequence) :
    (prependCuts L next).IsCuttingSequence := by
  induction L with
  | nil => exact hnext
  | cons ia rest ih => exact ih

/-- Running the prepended branch performs the listed cuts first. -/
theorem run_prependBranch (L : List (ℕ × Finset M.Atom)) {next : OperationTree M V}
    (b : OperationTree.Branch next) (s : OperationTree.State M V) :
    (prependBranch L b).run s =
      b.run ⟨L.foldl (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2) s.molecule,
        s.restriction⟩ := by
  induction L generalizing s with
  | nil => rfl
  | cons ia rest ih =>
      change (prependBranch rest b).run ⟨s.molecule.cutAt ia.1 ia.2, s.restriction⟩ = _
      rw [ih]
      rfl

/-- The listed cuts are legal, in order, on a molecule. -/
def Legal : M.CutMolecule → List (ℕ × Finset M.Atom) → Prop
  | _, [] => True
  | mol, ia :: rest => mol.LegalCut ia.1 ia.2 ∧ Legal (mol.cutAt ia.1 ia.2) rest

theorem legal_append (L₁ L₂ : List (ℕ × Finset M.Atom)) (mol : M.CutMolecule) :
    Legal mol (L₁ ++ L₂) ↔
      Legal mol L₁ ∧ Legal (L₁.foldl (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2) mol) L₂ := by
  induction L₁ generalizing mol with
  | nil => simp [Legal]
  | cons ia rest ih =>
      simp only [List.cons_append, Legal, List.foldl_cons]
      rw [ih]
      exact and_assoc.symm

/-- A legal cut list and a legal continuation give a legal branch. -/
theorem legal_prependBranch (L : List (ℕ × Finset M.Atom)) {next : OperationTree M V}
    (b : OperationTree.Branch next) (s : OperationTree.State M V) (hL : Legal s.molecule L)
    (hb : b.Legal ⟨L.foldl (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2) s.molecule,
      s.restriction⟩) :
    (prependBranch L b).Legal s := by
  induction L generalizing s with
  | nil => exact hb
  | cons ia rest ih =>
      exact ⟨hL.1, ih ⟨s.molecule.cutAt ia.1 ia.2, s.restriction⟩ hL.2 hb⟩

end CutList

/-! ## The legacy cuts of a native cut tree -/

variable {N : MoleculeData} {M : RawIncidence} {T : Finset M.Atom} {d : ℕ}
  (base : BaseCorrespondence N M T) (hN : N.WellFormed) (hC : N.IsCMolecule)

/-- **The legacy components of the leaves of a native cut tree**: the legacy
states of its leaves, atom-free ones dropped, in leaf order. -/
def legacyLeaves : {O : ToyCutReadOutput N.incidence d} →
    Section15NativeCutTree N.incidence d O → {S B : Finset N.incidence.Atom} →
      NativeRealizes N d S B O → M.CutMolecule
  | _, .leaf _, S, B, _ => CutMolecule.optional (base.legacyState S B)
  | _, .cut hwf A free fixed, _, B, R =>
      if B = ∅ then [] else
        legacyLeaves free (R.cutFree hN hC hwf A) ++ legacyLeaves fixed (R.cutFixed hN hC hwf A)

/-- **The legacy cuts of a native cut tree**, acting from position `i`. -/
def legacyCuts : {O : ToyCutReadOutput N.incidence d} →
    Section15NativeCutTree N.incidence d O → {S B : Finset N.incidence.Atom} →
      NativeRealizes N d S B O → ℕ → List (ℕ × Finset M.Atom)
  | _, .leaf _, _, _, _, _ => []
  | _, .cut hwf A free fixed, _, B, R, i =>
      if B = ∅ then [] else
        (i, base.image (R.decodeSet A)) ::
          (legacyCuts free (R.cutFree hN hC hwf A) i ++
            legacyCuts fixed (R.cutFixed hN hC hwf A)
              (i + (legacyLeaves base hN hC free (R.cutFree hN hC hwf A)).length))

theorem legacyLeaves_of_empty : {O : ToyCutReadOutput N.incidence d} →
    (tree : Section15NativeCutTree N.incidence d O) → {S B : Finset N.incidence.Atom} →
      (R : NativeRealizes N d S B O) → B = ∅ → legacyLeaves base hN hC tree R = []
  | _, .leaf _, S, B, _, hB => by
      rw [legacyLeaves, CutMolecule.optional_of_eq]
      rw [BaseCorrespondence.legacyState_atoms, hB]
      rfl
  | _, .cut _ _ _ _, _, _, _, hB => by
      rw [legacyLeaves, ite_eq_left hB]

theorem legacyCuts_of_empty : {O : ToyCutReadOutput N.incidence d} →
    (tree : Section15NativeCutTree N.incidence d O) → {S B : Finset N.incidence.Atom} →
      (R : NativeRealizes N d S B O) → (i : ℕ) → B = ∅ → legacyCuts base hN hC tree R i = []
  | _, .leaf _, _, _, _, _, _ => rfl
  | _, .cut _ _ _ _, _, _, _, _, hB => by
      rw [legacyCuts, ite_eq_left hB]

/-- Every realized leaf lies inside the root's atoms. -/
theorem realizedLeaves_subset : {O : ToyCutReadOutput N.incidence d} →
    (tree : Section15NativeCutTree N.incidence d O) → {S B : Finset N.incidence.Atom} →
      (R : NativeRealizes N d S B O) → ∀ ro ∈ realizedLeaves hN hC tree R, ro.B ⊆ B
  | _, .leaf _, _, _, _, ro, hro => by
      rw [realizedLeaves, List.mem_singleton] at hro
      rw [hro]
  | _, .cut hwf A free fixed, _, _, R, ro, hro => by
      rw [realizedLeaves, List.mem_append] at hro
      rcases hro with hro | hro
      · exact (realizedLeaves_subset free (R.cutFree hN hC hwf A) ro hro).trans
          (R.decodeSet_subset A)
      · exact (realizedLeaves_subset fixed (R.cutFixed hN hC hwf A) ro hro).trans
          Finset.sdiff_subset

/-- **The legacy leaves are the legacy states of the realized leaves.** -/
theorem legacyLeaves_eq_flatMap : {O : ToyCutReadOutput N.incidence d} →
    (tree : Section15NativeCutTree N.incidence d O) → {S B : Finset N.incidence.Atom} →
      (R : NativeRealizes N d S B O) →
        legacyLeaves base hN hC tree R =
          (realizedLeaves hN hC tree R).flatMap
            fun ro => CutMolecule.optional (base.legacyState ro.S ro.B)
  | _, .leaf _, _, _, _ => by
      rw [legacyLeaves, realizedLeaves, List.flatMap_singleton]
  | _, .cut hwf A free fixed, _, B, R => by
      rw [legacyLeaves, realizedLeaves, List.flatMap_append,
        ← legacyLeaves_eq_flatMap free, ← legacyLeaves_eq_flatMap fixed]
      by_cases hB : B = ∅
      · rw [ite_eq_left hB, legacyLeaves_of_empty base hN hC free _
          (Finset.subset_empty.mp (hB ▸ R.decodeSet_subset A)),
          legacyLeaves_of_empty base hN hC fixed _
            (Finset.subset_empty.mp ((Finset.sdiff_subset).trans (Finset.subset_empty.mpr hB)))]
        rfl
      · rw [ite_eq_right hB]

/-- **The legacy cuts are legal and replace the root's legacy component by the
legacy leaves.**  From any molecule `pre ++ legacyState S B :: post` with
`B ≠ ∅` and `pre` of length `i`. -/
theorem legal_and_foldl_legacyCuts : {O : ToyCutReadOutput N.incidence d} →
    (tree : Section15NativeCutTree N.incidence d O) → {S B : Finset N.incidence.Atom} →
      (R : NativeRealizes N d S B O) → (pre post : M.CutMolecule) → B ≠ ∅ →
        CutList.Legal (pre ++ base.legacyState S B :: post)
            (legacyCuts base hN hC tree R pre.length) ∧
          (legacyCuts base hN hC tree R pre.length).foldl
              (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2) (pre ++ base.legacyState S B :: post) =
            pre ++ legacyLeaves base hN hC tree R ++ post
  | _, .leaf _, S, B, _, pre, post, hB => by
      refine ⟨trivial, ?_⟩
      rw [legacyLeaves, CutMolecule.optional_of_ne]
      · simp only [legacyCuts, List.foldl_nil, List.append_assoc, List.singleton_append]
      · rw [BaseCorrespondence.legacyState_atoms]
        intro h
        apply hB
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        have := (base.mem_image_iff B a).mpr ha
        rw [h] at this
        exact Finset.notMem_empty _ this
  | _, .cut hwf A free fixed, S, B, R, pre, post, hB => by
      set Af := R.decodeSet A with hAf
      set C := base.legacyState S B with hCdef
      have hget : (pre ++ C :: post)[pre.length]? = some C := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
      have hcut : (pre ++ C :: post).cutAt pre.length (base.image Af) =
          pre ++ CutMolecule.optional (base.legacyState S Af) ++
            CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post := by
        rw [CutMolecule.cutAt_eq_append _ hget, List.take_left, hCdef,
          base.legacyState_piece, base.legacyState_remainder]
        congr 1
        rw [List.drop_length_add_append]
        rfl
      have hlegal₀ : (pre ++ C :: post).LegalCut pre.length (base.image Af) :=
        ⟨C, hget, by
          rw [hCdef, BaseCorrespondence.legacyState_atoms]
          exact Finset.image_subset_image (R.decodeSet_subset A)⟩
      -- the free side, acting at the same position
      have hfree : CutList.Legal (pre ++ CutMolecule.optional (base.legacyState S Af) ++
            (CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post))
            (legacyCuts base hN hC free (R.cutFree hN hC hwf A) pre.length) ∧
          (legacyCuts base hN hC free (R.cutFree hN hC hwf A) pre.length).foldl
              (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2)
              (pre ++ CutMolecule.optional (base.legacyState S Af) ++
                (CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post)) =
            pre ++ legacyLeaves base hN hC free (R.cutFree hN hC hwf A) ++
              (CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post) := by
        by_cases hA : Af = ∅
        · rw [legacyCuts_of_empty base hN hC free _ _ hA,
            legacyLeaves_of_empty base hN hC free _ hA, CutMolecule.optional_of_eq]
          · exact ⟨trivial, rfl⟩
          · rw [BaseCorrespondence.legacyState_atoms, hA]
            rfl
        · rw [CutMolecule.optional_of_ne]
          · have h := legal_and_foldl_legacyCuts free (R.cutFree hN hC hwf A) pre
              (CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post) hA
            simpa only [List.append_assoc, List.singleton_append] using h
          · rw [BaseCorrespondence.legacyState_atoms]
            intro h
            apply hA
            apply Finset.eq_empty_of_forall_notMem
            intro a ha
            have := (base.mem_image_iff Af a).mpr ha
            rw [h] at this
            exact Finset.notMem_empty _ this
      -- the fixed side, after the legacy leaves of the free side
      have hfixed : CutList.Legal (pre ++ legacyLeaves base hN hC free (R.cutFree hN hC hwf A) ++
            (CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post))
            (legacyCuts base hN hC fixed (R.cutFixed hN hC hwf A)
              (pre.length + (legacyLeaves base hN hC free (R.cutFree hN hC hwf A)).length)) ∧
          (legacyCuts base hN hC fixed (R.cutFixed hN hC hwf A)
              (pre.length + (legacyLeaves base hN hC free (R.cutFree hN hC hwf A)).length)).foldl
              (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2)
              (pre ++ legacyLeaves base hN hC free (R.cutFree hN hC hwf A) ++
                (CutMolecule.optional (base.legacyState (S \ Af) (B \ Af)) ++ post)) =
            pre ++ (legacyLeaves base hN hC free (R.cutFree hN hC hwf A) ++
              legacyLeaves base hN hC fixed (R.cutFixed hN hC hwf A)) ++ post := by
        by_cases hBA : B \ Af = ∅
        · rw [legacyCuts_of_empty base hN hC fixed _ _ hBA,
            legacyLeaves_of_empty base hN hC fixed _ hBA, CutMolecule.optional_of_eq]
          · refine ⟨trivial, ?_⟩
            simp only [List.foldl_nil, List.append_nil, List.nil_append]
          · rw [BaseCorrespondence.legacyState_atoms, hBA]
            rfl
        · rw [CutMolecule.optional_of_ne]
          · have h := legal_and_foldl_legacyCuts fixed (R.cutFixed hN hC hwf A)
              (pre ++ legacyLeaves base hN hC free (R.cutFree hN hC hwf A)) post hBA
            rw [List.length_append] at h
            simpa only [List.append_assoc, List.singleton_append] using h
          · rw [BaseCorrespondence.legacyState_atoms]
            intro h
            apply hBA
            apply Finset.eq_empty_of_forall_notMem
            intro a ha
            have := (base.mem_image_iff (B \ Af) a).mpr ha
            rw [h] at this
            exact Finset.notMem_empty _ this
      rw [legacyCuts, ite_eq_right hB, legacyLeaves, ite_eq_right hB]
      refine ⟨⟨hlegal₀, ?_⟩, ?_⟩
      · rw [hcut, CutList.legal_append]
        refine ⟨by simpa only [List.append_assoc] using hfree.1, ?_⟩
        have h₁ := hfree.2
        simp only [List.append_assoc] at h₁ ⊢
        rw [h₁]
        simpa only [List.append_assoc] using hfixed.1
      · rw [List.foldl_cons, hcut, List.foldl_append]
        have h₁ := hfree.2
        simp only [List.append_assoc] at h₁ ⊢
        rw [h₁]
        simpa only [List.append_assoc] using hfixed.2

end
end Boltzmann.Estimates.Section15QuantitativeTree
