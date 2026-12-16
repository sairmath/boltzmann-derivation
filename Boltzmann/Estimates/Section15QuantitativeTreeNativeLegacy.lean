module

public import Boltzmann.Estimates.Section15QuantitativeTreeNativeState
public import Boltzmann.Estimates.Section15QuantitativeTreePieceMatch
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Section 15 trees: native piece states as legacy components

Source: arXiv:2408.07818v3, Definition 8.3 and Remark 8.6 (printed pages
68--70) and Definition 8.11 (printed page 71); page 178 ("first cut `Mℓ` as
free, then cut it using Proposition 15.1").

The Chapter 15 word cuts the class molecule `M` (a legacy `RawIncidence`,
whose components are `CutComponent`s of Definition 8.3) and runs
Proposition 15.1 on a native source `N` (a C-molecule).  A
`BaseCorrespondence N M T` identifies `N` with a set `T` of atoms of `M` (for
the word: the top layer `Mℓ`): atoms, ports, incidence, sides and kinds; the
form of every port of `N` is the legacy form of the first piece
`(whole M).piece T`; and `T` is segment-local (the atoms of `T` on the maximal
ov-segment of a port of `T`, and those it sees, are the atoms of the ports of
its `N`-edge).

For a piece state `(S, B)` of `N` the legacy component is
`legacyState S B = (remainderOf M (Tᶜ ∪ S)).piece B` (atoms read in `M`).
This module proves:

* the legacy piece algebra of the cut sequence: `legacyState univ univ` is the
  first piece `(whole M).piece T`, its pieces and remainders are again
  legacy states (`legacyState_piece`, `legacyState_remainder`);
* the piece forms agree, `M.piecePortForm (Tᶜ ∪ S) B = N.piecePortForm S B`
  at corresponding ports (`legacy_piecePortForm`), hence
  `(legacyState S B).portForm` is the native form;
* the composition law of native realizations
  (`NativeRealizes.piecePortForm_eq`): an output realizing `(S, B)` reads its
  own piece state `(S', B')` as the source state `((S \ B) ∪ S', B')`;
* piece correspondences (`PieceMatch`) output → source → legacy, and with
  them the agreement of every Definition 8.11 shape of a native output with
  the legacy shape of the corresponding legacy component
  (`legacyState_isTwo_iff`, ..., `legacyState_isFortyFour_iff`).

Nonclaims: the legacy cut sequence, classification and counts are not
treated here; no base correspondence is constructed; nothing about
Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.CutComponent

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## The composition law of native realizations -/

namespace NativeRealizes

variable {N : MoleculeData} {d : ℕ} {S B : Finset N.incidence.Atom}
  {O : ToyCutReadOutput N.incidence d} (R : NativeRealizes N d S B O)
include R

theorem isCMolecule (hC : N.IsCMolecule) : O.1.incidence.IsCMolecule := fun a => by
  rw [R.atomKind_eq]
  exact hC _

theorem decodeSet_subset_decodeSet {A A' : Finset O.1.incidence.Atom} (h : A ⊆ A') :
    R.decodeSet A ⊆ R.decodeSet A' := Finset.image_subset_image h

theorem decodeSet_univ : R.decodeSet Finset.univ = B := by
  ext x
  constructor
  · intro hx
    exact R.decodeSet_subset Finset.univ hx
  · intro hx
    obtain ⟨a, rfl⟩ := R.atomOf_surjOn x hx
    exact (R.mem_decodeSet_iff Finset.univ a).mpr (Finset.mem_univ a)

theorem decodeSet_singleton (a : O.1.incidence.Atom) : R.decodeSet {a} = {R.atomOf a} := by
  unfold decodeSet
  rw [Finset.image_singleton]

theorem decodeSet_erase (A : Finset O.1.incidence.Atom) (a : O.1.incidence.Atom) :
    R.decodeSet (A.erase a) = (R.decodeSet A).erase (R.atomOf a) := by
  unfold decodeSet
  exact Finset.image_erase R.atomOf_injective A a

/-- A source port of the decoded edge with an atom in `B` comes from a port of
the output. -/
theorem forall_port_iff (q : O.1.incidence.Port) (P : N.incidence.Atom → Prop) :
    (∀ r, O.1.incidence.portEdge r = O.1.incidence.portEdge q →
        P (R.atomOf (O.1.incidence.portAtom r))) ↔
      ∀ r : N.incidence.Port, N.incidence.portEdge r = N.incidence.portEdge (R.portOf q) →
        N.incidence.portAtom r ∈ B → P (N.incidence.portAtom r) := by
  constructor
  · intro hall r hr hrB
    obtain ⟨r', rfl⟩ := R.portOf_surjOn r hrB
    rw [← R.portAtom_eq]
    exact hall r' ((R.portEdge_eq_iff r' q).mpr hr)
  · intro hall r hr
    rw [R.portAtom_eq]
    exact hall _ ((R.portEdge_eq_iff r q).mp hr) (R.portOf_mem r)

/-- **The composition law.**  An output realizing `(S, B)` reads its own piece
state `(S', B')` as the source state `((S \ B) ∪ S', B')`. -/
theorem piecePortForm_eq (hN : N.WellFormed) (hC : N.IsCMolecule)
    {S' B' : Finset O.1.incidence.Atom} (hB'S' : B' ⊆ S') {q : O.1.incidence.Port}
    (hq : O.1.incidence.portAtom q ∈ B') :
    O.1.incidence.piecePortForm S' B' q =
      N.incidence.piecePortForm ((S \ B) ∪ R.decodeSet S') (R.decodeSet B') (R.portOf q) := by
  have hpB' : N.incidence.portAtom (R.portOf q) ∈ R.decodeSet B' := by
    rw [← R.portAtom_eq]
    exact (R.mem_decodeSet_iff B' _).mpr hq
  have hpB : N.incidence.portAtom (R.portOf q) ∈ B := R.portOf_mem q
  have hS'B : R.decodeSet S' ⊆ B := R.decodeSet_subset S'
  have hB'S'd : R.decodeSet B' ⊆ R.decodeSet S' := R.decodeSet_subset_decodeSet hB'S'
  rw [cMolecule_piecePortForm R.wellFormed.linePathWellFormed (R.isCMolecule hC) S' B' hq,
    cMolecule_piecePortForm hN.linePathWellFormed hC _ _ hpB', R.form_eq q,
    cMolecule_piecePortForm hN.linePathWellFormed hC S B hpB]
  set E := N.incidence.portEdge (R.portOf q) with hE
  -- the output conditions, read on the source edge
  have houtO : (∃ r, O.1.incidence.portEdge r = O.1.incidence.portEdge q ∧
        O.1.incidence.portAtom r ∉ S') ↔
      ∃ r : N.incidence.Port, N.incidence.portEdge r = E ∧ N.incidence.portAtom r ∈ B ∧
        N.incidence.portAtom r ∉ R.decodeSet S' := by
    rw [← R.exists_port_iff q (fun x => x ∉ R.decodeSet S')]
    simp only [R.mem_decodeSet_iff]
  have hallO : (∀ r, O.1.incidence.portEdge r = O.1.incidence.portEdge q →
        O.1.incidence.portAtom r ∈ B') ↔
      ∀ r : N.incidence.Port, N.incidence.portEdge r = E → N.incidence.portAtom r ∈ B →
        N.incidence.portAtom r ∈ R.decodeSet B' := by
    rw [← R.forall_port_iff q (fun x => x ∈ R.decodeSet B')]
    simp only [R.mem_decodeSet_iff]
  by_cases hout : ∃ r : N.incidence.Port, N.incidence.portEdge r = E ∧
      N.incidence.portAtom r ∈ B ∧ N.incidence.portAtom r ∉ R.decodeSet S'
  · obtain ⟨r, hr, hrB, hrS'⟩ := hout
    have hr'' : N.incidence.portAtom r ∉ (S \ B) ∪ R.decodeSet S' := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_sdiff.mp h).2 hrB
      · exact hrS' h
    rw [ite_eq_left (houtO.mpr ⟨r, hr, hrB, hrS'⟩), ite_eq_left ⟨r, hr, hr''⟩]
  · rw [ite_eq_right (fun h => hout (houtO.mp h))]
    -- every port of `E` in `B` lies in `S'`
    have hin : ∀ r : N.incidence.Port, N.incidence.portEdge r = E →
        N.incidence.portAtom r ∈ B → N.incidence.portAtom r ∈ R.decodeSet S' :=
      fun r hr hrB => by
        by_contra hrS'
        exact hout ⟨r, hr, hrB, hrS'⟩
    have houtS : (∃ r : N.incidence.Port, N.incidence.portEdge r = E ∧
          N.incidence.portAtom r ∉ S) ↔
        ∃ r : N.incidence.Port, N.incidence.portEdge r = E ∧
          N.incidence.portAtom r ∉ (S \ B) ∪ R.decodeSet S' := by
      constructor
      · rintro ⟨r, hr, hrS⟩
        refine ⟨r, hr, fun h => ?_⟩
        rcases Finset.mem_union.mp h with h | h
        · exact hrS (Finset.mem_sdiff.mp h).1
        · exact hrS (R.subset (hS'B h))
      · rintro ⟨r, hr, hrS⟩
        refine ⟨r, hr, fun h => hrS ?_⟩
        by_cases hrB : N.incidence.portAtom r ∈ B
        · exact Finset.mem_union_right _ (hin r hr hrB)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hrB⟩)
    by_cases hall : ∀ r : N.incidence.Port, N.incidence.portEdge r = E →
        N.incidence.portAtom r ∈ B → N.incidence.portAtom r ∈ R.decodeSet B'
    · rw [ite_eq_left (hallO.mpr hall)]
      have hallB : (∀ r : N.incidence.Port, N.incidence.portEdge r = E →
            N.incidence.portAtom r ∈ B) ↔
          ∀ r : N.incidence.Port, N.incidence.portEdge r = E →
            N.incidence.portAtom r ∈ R.decodeSet B' := by
        constructor
        · intro h r hr
          exact hall r hr (h r hr)
        · intro h r hr
          exact hS'B (hB'S'd (h r hr))
      simp only [houtS, hallB]
    · rw [ite_eq_right (fun h => hall (hallO.mp h))]
      obtain ⟨r, hr, hrB, hrB'⟩ : ∃ r : N.incidence.Port, N.incidence.portEdge r = E ∧
          N.incidence.portAtom r ∈ B ∧ N.incidence.portAtom r ∉ R.decodeSet B' := by
        by_contra hcon
        apply hall
        intro r hr hrB
        by_contra hrB'
        exact hcon ⟨r, hr, hrB, hrB'⟩
      have hnotS : ¬ ∃ r' : N.incidence.Port, N.incidence.portEdge r' = E ∧
          N.incidence.portAtom r' ∉ (S \ B) ∪ R.decodeSet S' := by
        rintro ⟨r', hr', hr'S⟩
        have hr'out : N.incidence.portAtom r' ∉ S := fun h => (houtS.mpr ⟨r', hr', hr'S⟩).elim
          fun r'' ⟨_, hr''⟩ => by
            exact hr'S (by
              by_cases hrB'' : N.incidence.portAtom r' ∈ B
              · exact Finset.mem_union_right _ (hin r' hr' hrB'')
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hrB''⟩))
        rcases ports_of_edge_eq hN.linePathWellFormed hr hr' with h | h | h
        · exact hrB' (h ▸ hpB')
        · exact hr'out (h ▸ R.subset hpB)
        · exact hr'out (h ▸ R.subset hrB)
      have hnotAll : ¬ ∀ r' : N.incidence.Port, N.incidence.portEdge r' = E →
          N.incidence.portAtom r' ∈ R.decodeSet B' := fun h => hrB' (h r hr)
      rw [ite_eq_right hnotS, ite_eq_right hnotAll]

/-- In the output a port sees an atom exactly when its source port sees the
decoded atom. -/
theorem seesAtom_iff (hC : N.IsCMolecule) (q : O.1.incidence.Port) (t : O.1.incidence.Atom) :
    N.incidence.SeesAtom (R.portOf q) (R.atomOf t) ↔ O.1.incidence.SeesAtom q t := by
  rw [cMolecule_seesAtom_iff hC, cMolecule_seesAtom_iff (R.isCMolecule hC)]
  constructor
  · rintro ⟨r, hr, hrs, hra⟩
    have hrB : N.incidence.portAtom r ∈ B := hra ▸ R.atomOf_mem t
    obtain ⟨r', rfl⟩ := R.portOf_surjOn r hrB
    refine ⟨r', (R.portEdge_eq_iff r' q).mpr hr, ?_, ?_⟩
    · rw [R.portSide_eq, R.portSide_eq]
      exact hrs
    · apply R.atomOf_injective
      rw [R.portAtom_eq, hra]
  · rintro ⟨r, hr, hrs, hra⟩
    refine ⟨R.portOf r, (R.portEdge_eq_iff r q).mp hr, ?_, ?_⟩
    · rw [← R.portSide_eq, ← R.portSide_eq]
      exact hrs
    · rw [← R.portAtom_eq, hra]

/-- **The output state `(S', B')` corresponds to the source state
`((S \ B) ∪ S', B')`.** -/
def pieceMatch (hN : N.WellFormed) (hC : N.IsCMolecule) (S' B' : Finset O.1.incidence.Atom)
    (hB'S' : B' ⊆ S') :
    PieceMatch O.1.incidence N.incidence S' B' ((S \ B) ∪ R.decodeSet S') (R.decodeSet B') where
  atom := R.atomOf
  atom_inj a _ b _ h := R.atomOf_injective h
  atom_mem a ha := (R.mem_decodeSet_iff B' a).mpr ha
  atom_surj y hy := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a, ha, rfl⟩
  port := R.portOf
  port_inj p q _ _ h := R.portOf_injective h
  port_surj p' hp' := by
    obtain ⟨q, rfl⟩ := R.portOf_surjOn p' (R.decodeSet_subset B' hp')
    refine ⟨q, ?_, rfl⟩
    rw [← R.mem_decodeSet_iff B', R.portAtom_eq]
    exact hp'
  portAtom_eq p _ := (R.portAtom_eq p).symm
  portSide_eq p _ := (R.portSide_eq p).symm
  kindX a _ := R.isCMolecule hC a
  kindY y _ := hC y
  form_eq p hp := (R.piecePortForm_eq hN hC hB'S' hp).symm
  sees_iff p _ t _ := R.seesAtom_iff hC p t

theorem sdiff_union_decodeSet_univ : (S \ B) ∪ R.decodeSet Finset.univ = S := by
  rw [R.decodeSet_univ, Finset.sdiff_union_of_subset R.subset]

/-- The erased states of the output and of the source correspond. -/
theorem pieceIsTwoAt_erase_iff (hN : N.WellFormed) (hC : N.IsCMolecule)
    {m n : O.1.incidence.Atom} (hmn : m ≠ n) :
    N.incidence.PieceIsTwoAt (S.erase (R.atomOf m)) {R.atomOf n} (R.atomOf n) ↔
      O.1.incidence.PieceIsTwoAt (Finset.univ.erase m) {n} n := by
  have h : N.incidence.PieceIsTwoAt ((S \ B) ∪ R.decodeSet (Finset.univ.erase m))
      (R.decodeSet {n}) (R.atomOf n) ↔ O.1.incidence.PieceIsTwoAt (Finset.univ.erase m) {n} n :=
    (R.pieceMatch hN hC (Finset.univ.erase m) {n} (by
      rw [Finset.singleton_subset_iff]
      exact Finset.mem_erase.mpr ⟨Ne.symm hmn, Finset.mem_univ n⟩)).pieceIsTwoAt_iff
      (Finset.mem_singleton_self n)
  have hS : (S \ B) ∪ R.decodeSet (Finset.univ.erase m) = S.erase (R.atomOf m) := by
    rw [R.decodeSet_erase, R.decodeSet_univ]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro (⟨hxS, hxB⟩ | ⟨hxm, hxB⟩)
      · exact ⟨fun h => hxB (h ▸ R.atomOf_mem m), hxS⟩
      · exact ⟨hxm, R.subset hxB⟩
    · rintro ⟨hxm, hxS⟩
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxm, hxB⟩
      · exact Or.inl ⟨hxS, hxB⟩
  rw [hS, R.decodeSet_singleton] at h
  exact h

end NativeRealizes

/-! ## Base correspondences -/

/-- **A base correspondence** of a native source `N` with a set `T` of atoms of
the legacy molecule `M`: atoms and ports of `N` are those of `T`, with the same
incidence, sides and kinds; an edge map reads the port edges; the form of
every port of `N` is the legacy form of the first piece `T` of the whole `M`;
and `T` is segment-local: the atoms of `T` on the maximal ov-segment of a port
of `T`, and those it sees, are the atoms of the ports of its `N`-edge. -/
structure BaseCorrespondence (N : MoleculeData) (M : RawIncidence) (T : Finset M.Atom) where
  atomOf : N.incidence.Atom → M.Atom
  atomOf_injective : Function.Injective atomOf
  atomOf_mem : ∀ a, atomOf a ∈ T
  atomOf_surjOn : ∀ x ∈ T, ∃ a, atomOf a = x
  portOf : N.incidence.Port → M.Port
  portOf_injective : Function.Injective portOf
  portOf_surjOn : ∀ p : M.Port, M.portAtom p ∈ T → ∃ q, portOf q = p
  portAtom_eq : ∀ q, atomOf (N.incidence.portAtom q) = M.portAtom (portOf q)
  portSide_eq : ∀ q, N.incidence.portSide q = M.portSide (portOf q)
  atomKind_eq : ∀ a, M.atomKind (atomOf a) = N.incidence.atomKind a
  edgeOf : N.incidence.Edge → M.Edge
  portEdge_eq : ∀ q, edgeOf (N.incidence.portEdge q) = M.portEdge (portOf q)
  form_eq : ∀ q, N.incidence.edgeForm (N.incidence.portEdge q) =
    M.piecePortForm Finset.univ T (portOf q)
  segment_iff : ∀ q, ∀ x ∈ T, (x ∈ M.segmentAtoms (M.portEdge (portOf q)) ↔
    ∃ r, N.incidence.portEdge r = N.incidence.portEdge q ∧ atomOf (N.incidence.portAtom r) = x)
  sees_iff : ∀ q, ∀ x ∈ T, (M.SeesAtom (portOf q) x ↔
    ∃ y, atomOf y = x ∧ N.incidence.SeesAtom q y)

namespace BaseCorrespondence

variable {N : MoleculeData} {M : RawIncidence} {T : Finset M.Atom}
  (base : BaseCorrespondence N M T)

/-- The legacy atoms of a set of source atoms. -/
def image (X : Finset N.incidence.Atom) : Finset M.Atom := X.image base.atomOf

theorem mem_image_iff (X : Finset N.incidence.Atom) (a : N.incidence.Atom) :
    base.atomOf a ∈ base.image X ↔ a ∈ X := by
  unfold image
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [base.atomOf_injective hba] at hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem image_subset (X : Finset N.incidence.Atom) : base.image X ⊆ T := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact base.atomOf_mem a

theorem image_univ : base.image Finset.univ = T := by
  ext x
  constructor
  · exact fun hx => base.image_subset _ hx
  · intro hx
    obtain ⟨a, rfl⟩ := base.atomOf_surjOn x hx
    exact (base.mem_image_iff _ a).mpr (Finset.mem_univ a)

/-- The surviving legacy atoms of the source state `S`: everything outside
`T`, and the atoms of `S`. -/
def survivors (S : Finset N.incidence.Atom) : Finset M.Atom := Tᶜ ∪ base.image S

theorem survivors_univ : base.survivors Finset.univ = Finset.univ := by
  unfold survivors
  rw [base.image_univ]
  ext x
  simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
  exact (Classical.em (x ∈ T)).symm

theorem mem_survivors_iff (S : Finset N.incidence.Atom) (a : N.incidence.Atom) :
    base.atomOf a ∈ base.survivors S ↔ a ∈ S := by
  unfold survivors
  rw [Finset.mem_union, Finset.mem_compl, base.mem_image_iff]
  constructor
  · rintro (h | h)
    · exact absurd (base.atomOf_mem a) h
    · exact h
  · exact Or.inr

/-- **The legacy component of the source piece state `(S, B)`.** -/
def legacyState (S B : Finset N.incidence.Atom) : M.CutComponent :=
  (remainderOf M (base.survivors S)).piece (base.image B)

/-- The root state is the first piece `(whole M).piece T` of the word. -/
theorem legacyState_univ : base.legacyState Finset.univ Finset.univ = (whole M).piece T := by
  unfold legacyState whole
  rw [base.survivors_univ, base.image_univ]

theorem legacyState_atoms (S B : Finset N.incidence.Atom) :
    (base.legacyState S B).atoms = base.image B := rfl

/-- Cutting the legacy state as free keeps the survivors. -/
theorem legacyState_piece (S B A : Finset N.incidence.Atom) :
    (base.legacyState S B).piece (base.image A) = base.legacyState S A := rfl

/-- The legacy remainder of a cut piece of a remainder of the whole molecule. -/
theorem piece_remainderOf_remainder (M : RawIncidence) (V X A : Finset M.Atom) :
    ((remainderOf M V).piece X).remainder A = (remainderOf M (V \ A)).piece (X \ A) := by
  have hdead : ∀ e : M.Edge, (((remainderOf M V).piece X).remainder A).dead e ↔
      ((remainderOf M (V \ A)).piece (X \ A)).dead e := by
    intro e
    have h := congrArg (fun C : M.CutComponent => C.dead e) (remainder_remainderOf M V A)
    exact Iff.of_eq h
  cases h₁ : ((remainderOf M V).piece X).remainder A with
  | mk atoms₁ dead₁ congr₁ =>
    cases h₂ : (remainderOf M (V \ A)).piece (X \ A) with
    | mk atoms₂ dead₂ congr₂ =>
      have hatoms : atoms₁ = atoms₂ := by
        have e₁ := congrArg CutComponent.atoms h₁
        have e₂ := congrArg CutComponent.atoms h₂
        simp only [remainder_atoms, piece_atoms] at e₁ e₂
        rw [← e₁, ← e₂]
      have hd : dead₁ = dead₂ := by
        funext e
        apply propext
        have h' := hdead e
        rw [h₁, h₂] at h'
        exact h'
      subst hatoms
      subst hd
      rfl

/-- Cutting the legacy state as fixed is the legacy state of the fixed side. -/
theorem legacyState_remainder (S B A : Finset N.incidence.Atom) :
    (base.legacyState S B).remainder (base.image A) = base.legacyState (S \ A) (B \ A) := by
  unfold legacyState
  rw [piece_remainderOf_remainder]
  have hsurv : base.survivors S \ base.image A = base.survivors (S \ A) := by
    ext x
    unfold survivors image
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro ⟨hx | ⟨a, haS, rfl⟩, hxA⟩
      · exact Or.inl hx
      · exact Or.inr ⟨a, ⟨haS, fun haA => hxA ⟨a, haA, rfl⟩⟩, rfl⟩
    · rintro (hx | ⟨a, ⟨haS, haA⟩, rfl⟩)
      · exact ⟨Or.inl hx, fun ⟨a, _, hax⟩ => hx (hax ▸ base.atomOf_mem a)⟩
      · refine ⟨Or.inr ⟨a, haS, rfl⟩, fun ⟨b, hbA, hba⟩ => haA ?_⟩
        rwa [base.atomOf_injective hba] at hbA
  have himage : base.image B \ base.image A = base.image (B \ A) := by
    unfold image
    rw [Finset.image_sdiff _ _ base.atomOf_injective]
  rw [hsurv, himage]

/-! ## The piece forms agree -/

theorem kind_C (hC : N.IsCMolecule) (a : N.incidence.Atom) :
    M.atomKind (base.atomOf a) = .C := by
  rw [base.atomKind_eq]
  exact hC a

/-- The atoms of `T` on the segment of a port are those of its `N`-edge. -/
theorem segmentIntact_survivors_iff (S : Finset N.incidence.Atom) (q : N.incidence.Port) :
    M.SegmentIntact (base.survivors S) (M.portEdge (base.portOf q)) ↔
      ∀ r, N.incidence.portEdge r = N.incidence.portEdge q → N.incidence.portAtom r ∈ S := by
  constructor
  · intro hint r hr
    have hx : base.atomOf (N.incidence.portAtom r) ∈ M.segmentAtoms (M.portEdge (base.portOf q)) :=
      (base.segment_iff q _ (base.atomOf_mem _)).mpr ⟨r, hr, rfl⟩
    exact (base.mem_survivors_iff S _).mp (hint hx)
  · intro hall x hx
    by_cases hxT : x ∈ T
    · obtain ⟨r, hr, rfl⟩ := (base.segment_iff q x hxT).mp hx
      exact (base.mem_survivors_iff S _).mpr (hall r hr)
    · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hxT)

theorem segmentIntact_image_iff (B : Finset N.incidence.Atom) (q : N.incidence.Port) :
    M.SegmentIntact (base.image B) (M.portEdge (base.portOf q)) ↔
      M.SegmentIntact T (M.portEdge (base.portOf q)) ∧
        ∀ r, N.incidence.portEdge r = N.incidence.portEdge q → N.incidence.portAtom r ∈ B := by
  constructor
  · intro hint
    refine ⟨fun x hx => base.image_subset B (hint hx), fun r hr => ?_⟩
    have hx : base.atomOf (N.incidence.portAtom r) ∈ M.segmentAtoms (M.portEdge (base.portOf q)) :=
      (base.segment_iff q _ (base.atomOf_mem _)).mpr ⟨r, hr, rfl⟩
    exact (base.mem_image_iff B _).mp (hint hx)
  · rintro ⟨hT, hall⟩ x hx
    obtain ⟨r, hr, rfl⟩ := (base.segment_iff q x (hT hx)).mp hx
    exact (base.mem_image_iff B _).mpr (hall r hr)

theorem exists_seen_iff (X : Finset N.incidence.Atom) (q : N.incidence.Port) :
    (∃ t ∈ base.image X, t ≠ M.portAtom (base.portOf q) ∧ M.SeesAtom (base.portOf q) t) ↔
      ∃ y ∈ X, y ≠ N.incidence.portAtom q ∧ N.incidence.SeesAtom q y := by
  constructor
  · rintro ⟨t, htX, htne, hsees⟩
    obtain ⟨y, hyX, rfl⟩ := Finset.mem_image.mp htX
    obtain ⟨y', hy', hsees'⟩ := (base.sees_iff q _ (base.atomOf_mem y)).mp hsees
    rw [base.atomOf_injective hy'] at hsees'
    refine ⟨y, hyX, fun h => htne ?_, hsees'⟩
    rw [h, base.portAtom_eq]
  · rintro ⟨y, hyX, hyne, hsees⟩
    refine ⟨base.atomOf y, (base.mem_image_iff X y).mpr hyX, fun h => hyne ?_,
      (base.sees_iff q _ (base.atomOf_mem y)).mpr ⟨y, rfl, hsees⟩⟩
    apply base.atomOf_injective
    rw [h, base.portAtom_eq]

/-- **The legacy piece forms are the native ones.**  At every port of an atom
of `B ⊆ S`, the form of Definition 8.3 of the piece `B` of the remainder at the
survivors of `S`, read in `M`, is the native piece form of `(S, B)` on `N`. -/
theorem legacy_piecePortForm (hN : N.WellFormed) (hC : N.IsCMolecule) (S B : Finset N.incidence.Atom)
    {q : N.incidence.Port} (hq : N.incidence.portAtom q ∈ B) :
    M.piecePortForm (base.survivors S) (base.image B) (base.portOf q) =
      N.incidence.piecePortForm S B q := by
  have hpath := hN.linePathWellFormed
  rw [cMolecule_piecePortForm hpath hC S B hq]
  set E := N.incidence.portEdge q with hE
  by_cases hout : ∃ r : N.incidence.Port, N.incidence.portEdge r = E ∧
      N.incidence.portAtom r ∉ S
  · rw [ite_eq_left hout]
    have hbroken : ¬ M.SegmentIntact (base.survivors S) (M.portEdge (base.portOf q)) := by
      rw [base.segmentIntact_survivors_iff S q]
      obtain ⟨r, hr, hrS⟩ := hout
      exact fun h => hrS (h r hr)
    rw [M.piecePortForm_of_broken hbroken, M.portForm_of_broken_cAtom hbroken]
    rw [← base.portAtom_eq]
    exact base.kind_C hC _
  · rw [ite_eq_right hout]
    have hintS : M.SegmentIntact (base.survivors S) (M.portEdge (base.portOf q)) := by
      rw [base.segmentIntact_survivors_iff S q]
      intro r hr
      by_contra hrS
      exact hout ⟨r, hr, hrS⟩
    -- the native form of the first piece
    have hbase := base.form_eq q
    by_cases hall : ∀ r : N.incidence.Port, N.incidence.portEdge r = E →
        N.incidence.portAtom r ∈ B
    · rw [ite_eq_left hall]
      by_cases hT : M.SegmentIntact T (M.portEdge (base.portOf q))
      · have hintB : M.SegmentIntact (base.image B) (M.portEdge (base.portOf q)) :=
          (base.segmentIntact_image_iff B q).mpr ⟨hT, hall⟩
        rw [M.piecePortForm_of_inside hintS hintB, hbase,
          M.piecePortForm_of_inside (M.segmentIntact_univ _) hT]
      · have hnotB : ¬ M.SegmentIntact (base.image B) (M.portEdge (base.portOf q)) :=
          fun h => hT ((base.segmentIntact_image_iff B q).mp h).1
        rw [hbase]
        -- both read whether the port sees a further atom of the piece
        have hseen : (∃ t ∈ base.image B, t ≠ M.portAtom (base.portOf q) ∧
              M.SeesAtom (base.portOf q) t) ↔
            ∃ t ∈ T, t ≠ M.portAtom (base.portOf q) ∧ M.SeesAtom (base.portOf q) t := by
          constructor
          · rintro ⟨t, htB, htne, hsees⟩
            exact ⟨t, base.image_subset B htB, htne, hsees⟩
          · rintro ⟨t, htT, htne, hsees⟩
            obtain ⟨y, rfl, hsy⟩ := (base.sees_iff q t htT).mp hsees
            obtain ⟨r, hr, _, hry⟩ := (cMolecule_seesAtom_iff hC q y).mp hsy
            refine ⟨base.atomOf y, (base.mem_image_iff B y).mpr ?_, htne, hsees⟩
            rw [← hry]
            exact hall r hr
        by_cases hsee : ∃ t ∈ T, t ≠ M.portAtom (base.portOf q) ∧ M.SeesAtom (base.portOf q) t
        · rw [M.piecePortForm_eq_bond hintS hnotB (hseen.mpr hsee),
            M.piecePortForm_eq_bond (M.segmentIntact_univ _) hT hsee]
        · rw [M.piecePortForm_eq_free hintS hnotB (fun h => hsee (hseen.mp h)),
            M.piecePortForm_eq_free (M.segmentIntact_univ _) hT hsee]
    · rw [ite_eq_right hall]
      have hnotB : ¬ M.SegmentIntact (base.image B) (M.portEdge (base.portOf q)) :=
        fun h => hall ((base.segmentIntact_image_iff B q).mp h).2
      apply M.piecePortForm_eq_free hintS hnotB
      rw [base.exists_seen_iff B q]
      rintro ⟨y, hyB, hyne, hsees⟩
      obtain ⟨r, hr, _, rfl⟩ := (cMolecule_seesAtom_iff hC q _).mp hsees
      apply hall
      intro r' hr'
      rcases ports_of_edge_eq hpath hr hr' with h | h | h
      · exact absurd (h ▸ rfl) hyne
      · exact h ▸ hq
      · exact h ▸ hyB

/-- The legacy component of a state carries the native forms. -/
theorem legacyState_portForm (hN : N.WellFormed) (hC : N.IsCMolecule)
    (hM : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (S B : Finset N.incidence.Atom)
    {q : N.incidence.Port} (hq : N.incidence.portAtom q ∈ B) :
    (base.legacyState S B).portForm (base.portOf q) = N.incidence.piecePortForm S B q := by
  unfold legacyState
  rw [piece_remainderOf_portForm M hM hacyclic hreg _ _
    (by rw [← base.portAtom_eq]; exact (base.mem_image_iff B _).mpr hq)]
  exact base.legacy_piecePortForm hN hC S B hq

/-- **The source state `(S, B)` corresponds to the legacy state.** -/
def pieceMatch (hN : N.WellFormed) (hC : N.IsCMolecule) (S B : Finset N.incidence.Atom) :
    PieceMatch N.incidence M S B (base.survivors S) (base.image B) where
  atom := base.atomOf
  atom_inj a _ b _ h := base.atomOf_injective h
  atom_mem a ha := (base.mem_image_iff B a).mpr ha
  atom_surj y hy := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a, ha, rfl⟩
  port := base.portOf
  port_inj p q _ _ h := base.portOf_injective h
  port_surj p' hp' := by
    obtain ⟨q, rfl⟩ := base.portOf_surjOn p' (base.image_subset B hp')
    refine ⟨q, ?_, rfl⟩
    rw [← base.mem_image_iff B, base.portAtom_eq]
    exact hp'
  portAtom_eq p _ := (base.portAtom_eq p).symm
  portSide_eq p _ := (base.portSide_eq p).symm
  kindX a _ := hC a
  kindY y hy := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact base.kind_C hC a
  form_eq p hp := base.legacy_piecePortForm hN hC S B hp
  sees_iff p _ t _ := by
    rw [base.sees_iff p _ (base.atomOf_mem t)]
    constructor
    · rintro ⟨y, hy, hsees⟩
      rwa [base.atomOf_injective hy] at hsees
    · intro hsees
      exact ⟨t, rfl, hsees⟩

/-- The erased source and legacy states correspond. -/
theorem pieceIsTwoAt_erase_iff (hN : N.WellFormed) (hC : N.IsCMolecule)
    (S : Finset N.incidence.Atom) (m n : N.incidence.Atom) :
    M.PieceIsTwoAt ((base.survivors S).erase (base.atomOf m)) {base.atomOf n} (base.atomOf n) ↔
      N.incidence.PieceIsTwoAt (S.erase m) {n} n := by
  have h : M.PieceIsTwoAt (base.survivors (S.erase m)) (base.image {n}) (base.atomOf n) ↔
      N.incidence.PieceIsTwoAt (S.erase m) {n} n :=
    (base.pieceMatch hN hC (S.erase m) {n}).pieceIsTwoAt_iff (Finset.mem_singleton_self n)
  have hS : base.survivors (S.erase m) = (base.survivors S).erase (base.atomOf m) := by
    unfold survivors image
    rw [Finset.image_erase base.atomOf_injective]
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_erase]
    constructor
    · rintro (hx | ⟨hxm, hxS⟩)
      · exact ⟨fun h => hx (h ▸ base.atomOf_mem m), Or.inl hx⟩
      · exact ⟨hxm, Or.inr hxS⟩
    · rintro ⟨hxm, hx | hxS⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hxm, hxS⟩
  have hB : base.image {n} = {base.atomOf n} := by
    unfold image
    rw [Finset.image_singleton]
  rw [hS, hB] at h
  exact h

end BaseCorrespondence

/-! ## Shapes of a native output and of its legacy component -/

section Shapes

variable {N : MoleculeData} {M : RawIncidence} {T : Finset M.Atom} {d : ℕ}
  (base : BaseCorrespondence N M T) (hN : N.WellFormed) (hC : N.IsCMolecule)
  {S B : Finset N.incidence.Atom} {O : ToyCutReadOutput N.incidence d}
  (R : NativeRealizes N d S B O)

/-- The piece correspondence output `(univ, univ)` → legacy state. -/
def outputLegacyMatch :
    PieceMatch O.1.incidence M Finset.univ Finset.univ
      (base.survivors ((S \ B) ∪ R.decodeSet Finset.univ))
      (base.image (R.decodeSet Finset.univ)) :=
  (R.pieceMatch hN hC Finset.univ Finset.univ (Finset.Subset.refl _)).trans
    (base.pieceMatch hN hC _ _)

theorem outputLegacyMatch_atom (a : O.1.incidence.Atom) :
    (outputLegacyMatch base hN hC R).atom a = base.atomOf (R.atomOf a) := rfl

theorem outputLegacyMatch_port (q : O.1.incidence.Port) :
    (outputLegacyMatch base hN hC R).port q = base.portOf (R.portOf q) := rfl

omit hN hC in
theorem survivors_output : base.survivors ((S \ B) ∪ R.decodeSet Finset.univ) =
    base.survivors S := by
  rw [R.sdiff_union_decodeSet_univ]

omit hN hC in
theorem image_output : base.image (R.decodeSet Finset.univ) = base.image B := by
  rw [R.decodeSet_univ]

include base hN hC R

/-- The erased output and legacy states correspond. -/
theorem output_pieceIsTwoAt_erase_iff {m n : O.1.incidence.Atom} (hmn : m ≠ n) :
    M.PieceIsTwoAt ((base.survivors ((S \ B) ∪ R.decodeSet Finset.univ)).erase
        ((outputLegacyMatch base hN hC R).atom m)) {(outputLegacyMatch base hN hC R).atom n}
        ((outputLegacyMatch base hN hC R).atom n) ↔
      O.1.incidence.PieceIsTwoAt (Finset.univ.erase m) {n} n := by
  rw [outputLegacyMatch_atom, outputLegacyMatch_atom, survivors_output base R,
    base.pieceIsTwoAt_erase_iff hN hC S (R.atomOf m) (R.atomOf n)]
  exact R.pieceIsTwoAt_erase_iff hN hC hmn

variable (hM : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
include hM hacyclic hreg

theorem legacyState_isTwo_iff :
    (base.legacyState S B).IsTwo ↔ O.1.incidence.PieceIsTwo Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isTwo_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsTwo_iff

theorem legacyState_isThree_iff :
    (base.legacyState S B).IsThree ↔ O.1.incidence.PieceIsThree Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isThree_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsThree_iff

theorem legacyState_isFour_iff :
    (base.legacyState S B).IsFour ↔ O.1.incidence.PieceIsFour Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isFour_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsFour_iff

theorem legacyState_isThirtyThree_iff :
    (base.legacyState S B).IsThirtyThree ↔
      O.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isThirtyThree_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsThirtyThree_iff

theorem legacyState_isFortyFour_iff :
    (base.legacyState S B).IsFortyFour ↔
      O.1.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isFortyFour_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsFortyFour_iff

theorem legacyState_isThirtyThreeA_iff :
    (base.legacyState S B).IsThirtyThreeA ↔
      O.1.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isThirtyThreeA_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsThirtyThreeA_iff
    fun _ _ _ _ hmn => output_pieceIsTwoAt_erase_iff base hN hC R hmn

theorem legacyState_isThirtyThreeB_iff :
    (base.legacyState S B).IsThirtyThreeB ↔
      O.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  unfold BaseCorrespondence.legacyState
  rw [piece_remainderOf_isThirtyThreeB_iff M hM hacyclic hreg, ← survivors_output base R,
    ← image_output base R]
  exact (outputLegacyMatch base hN hC R).pieceIsThirtyThreeB_iff
    fun _ _ _ _ hmn => output_pieceIsTwoAt_erase_iff base hN hC R hmn

end Shapes

end
end Boltzmann.Estimates.Section15QuantitativeTree
