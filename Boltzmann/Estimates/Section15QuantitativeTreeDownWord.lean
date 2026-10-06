module

public import Boltzmann.Estimates.Section15QuantitativeTreeSplit
public import Boltzmann.Estimates.Section15QuantitativeTreeTopBase
public import Boltzmann.Estimates.Section15QuantitativeTreeDown
public import Boltzmann.Estimates.Section15QuantitativeTreeNativeRun
public import Boltzmann.Estimates.Prop97InitialGainLeafLedger

/-!
# Section 15 trees: the DOWN word on the class

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, Case 2:

> "Alternatively, we can also perform the following cutting sequence: first
> cut `Mℓ` as free, then cut it using Proposition 15.1, then cut `M<ℓ` using
> DOWN."

with Definition 8.10 (printed page 70: deletions precede cuttings, splittings
may occur at any stage), Definition 8.9 and Definition 8.16.

The word acts on the class molecule `S` (on the actual route `S = M°`) with
no deletion: its single original branch keeps `S`.  Its tree is one finite
splitting by a profile `profileOf` (on the actual route the combined profile
of Proposition 15.1 read on the native core), followed, for the profile `p`,
by one cutting sequence:

* the top layer `Mℓ = atomsAt top` cut as free from the whole molecule;
* the legacy cuts of the native tree `trees p` of Proposition 15.1, read
  through a base correspondence `base` of its source `N` with `Mℓ`
  (`Section15QuantitativeTreeNativeRun`), at position `0`;
* the cuts of a recorded DOWN run on `M<ℓ` at the last position.

Proved here, on every leaf:

* the leaf is legal from the optional starting state of `S`
  (`downWord_legal`), and the leaves are as many as the profiles
  (`downWord_card_leaf`);
* its final molecule is the legacy top block of its profile followed by the
  DOWN pieces, and its cell lies in the fiber of its profile
  (`downWord_leaf_output`);
* the inherited gain set is `S`'s own, the stage reader is the identity, and a
  point of the leaf's support restriction is the chart image of a support
  point of the input in the leaf's cell (`downWord_mem_restriction`);
* the once-only gain ledger, from GAIN's `gainPaidOnce_of_legal`
  (`downWord_paidOnce`).

Nonclaims: the native trees, the profile and the DOWN run are parameters;
no classification, count or estimate of a leaf is proved here, and nothing
about Proposition 15.1, (15.5) or Proposition 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.HardSphere
open Boltzmann.Molecule.ActualProfileCutTree.P818
open Boltzmann.HardSphere.Proposition97Qualified

noncomputable section
attribute [local instance] Classical.propDecidable

/-! ## Cutting sequences -/

/-- A cutting sequence has one branch. -/
theorem branch_eq_of_isCuttingSequence {M : RawIncidence} {V : Type} :
    ∀ {t : OperationTree M V}, t.IsCuttingSequence → ∀ b b' : OperationTree.Branch t, b = b'
  | .leaf, _, .leaf, .leaf => rfl
  | .cut _ _ next, h, .cut b, .cut b' => by
      rw [branch_eq_of_isCuttingSequence (t := next) h b b']
  | .split _ _ _, h, _, _ => h.elim

/-- Prepending cuts keeps the splittings certified. -/
theorem splitCertified_prependCuts {M : RawIncidence} {V : Type} [MeasurableSpace V]
    (L : List (ℕ × Finset M.Atom)) {next : OperationTree M V}
    (h : OperationTree.P818.SplitCertified next) :
    OperationTree.P818.SplitCertified (CutList.prependCuts L next) := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact ih

/-- The atoms below the top layer are those outside it. -/
theorem univ_sdiff_topAtoms (data : MoleculeData) :
    Finset.univ \ TopMolecule.topAtoms data = data.belowTopAtoms := by
  ext a
  have htop : a ∈ TopMolecule.topAtoms data ↔
      (data.layers.atomLayer a).1 = data.layers.bounds.ellHi :=
    TopMolecule.mem_top_iff data.layers a
  have hle := AtomLayer.le_upper (data.layers.atomLayer a)
  rw [Finset.mem_sdiff, MoleculeData.mem_belowTopAtoms, htop]
  simp only [Finset.mem_univ, true_and]
  omega

/-! ## The word -/

namespace DownWord

variable {S : InitialGainMolecule} {d : ℕ} {N : MoleculeData}
  (base : BaseCorrespondence N S.molecule.data.incidence (TopMolecule.topAtoms S.molecule.data))
  (hN : N.WellFormed) (hC : N.IsCMolecule)

/-- The cuts of the top block: `Mℓ` cut as free, then the legacy cuts of the
native tree at position `0`. -/
def topCuts (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩) :
    List (ℕ × Finset S.molecule.data.incidence.Atom) :=
  (0, TopMolecule.topAtoms S.molecule.data) ::
    legacyCuts base hN hC tree (NativeRealizes.root N hN d) 0

/-- The legacy components of the top block. -/
def topLeaves (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩) :
    S.molecule.data.incidence.CutMolecule :=
  legacyLeaves base hN hC tree (NativeRealizes.root N hN d)

/-- **The cutting sequence of one profile**: the top block, then DOWN on
`M<ℓ` at the last position. -/
def profileSequence (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run) :
    OperationTree S.molecule.data.incidence
      (Definition73RealAssociatedVariables d S.molecule.data.incidence) :=
  CutList.prependCuts (topCuts base hN hC tree)
    (OperationTree.ofCuts _ _ (run.steps.map Prod.snd) (topLeaves base hN hC tree).length)

/-- Its only branch. -/
def profileBranch (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run) :
    OperationTree.Branch (profileSequence base hN hC tree run) :=
  CutList.prependBranch (topCuts base hN hC tree)
    (OperationTree.branchOfCuts _ _ (run.steps.map Prod.snd) (topLeaves base hN hC tree).length)

theorem profileSequence_isCuttingSequence (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run) :
    (profileSequence base hN hC tree run).IsCuttingSequence :=
  CutList.prependCuts_isCuttingSequence _ (OperationTree.ofCuts_isCuttingSequence _ _ _ _)

/-- **The run of one profile**: from the optional whole molecule, the top
block is legal and becomes the legacy leaves of the native tree, and DOWN
then cuts `M<ℓ` into its recorded pieces. -/
theorem profileBranch_legal_run (hT : (TopMolecule.topAtoms S.molecule.data).Nonempty)
    (hNne : (Finset.univ : Finset N.incidence.Atom) ≠ ∅)
    (tree : Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run)
    (hstart : run.start = S.molecule.data.belowTopAtoms) (hremaining : run.remaining = ∅)
    (restriction : Set (Definition73RealAssociatedVariables d S.molecule.data.incidence)) :
    (profileBranch base hN hC tree run).Legal
        ⟨CutMolecule.optional (CutComponent.remainderOf S.molecule.data.incidence Finset.univ),
          restriction⟩ ∧
      (profileBranch base hN hC tree run).run
          ⟨CutMolecule.optional (CutComponent.remainderOf S.molecule.data.incidence Finset.univ),
            restriction⟩ =
        ⟨topLeaves base hN hC tree ++ stepPieces S.molecule.data.incidence run.steps,
          restriction⟩ := by
  have hwhole : CutMolecule.optional
      (CutComponent.remainderOf S.molecule.data.incidence Finset.univ) =
      [CutComponent.whole S.molecule.data.incidence] := by
    apply CutMolecule.optional_of_ne
    obtain ⟨a, _⟩ := hT
    exact Finset.ne_empty_of_mem (Finset.mem_univ a)
  have hTne : TopMolecule.topAtoms S.molecule.data ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hT
  have hrem : (CutComponent.whole S.molecule.data.incidence).remainder
      (TopMolecule.topAtoms S.molecule.data) =
      CutComponent.remainderOf S.molecule.data.incidence S.molecule.data.belowTopAtoms := by
    unfold CutComponent.whole
    rw [CutComponent.remainder_remainderOf, univ_sdiff_topAtoms]
  have hfirst : CutMolecule.cutAt [CutComponent.whole S.molecule.data.incidence] 0
      (TopMolecule.topAtoms S.molecule.data) =
      [] ++ base.legacyState Finset.univ Finset.univ :: CutMolecule.optional
        (CutComponent.remainderOf S.molecule.data.incidence S.molecule.data.belowTopAtoms) := by
    rw [CutMolecule.cutAt_eq_append _ (show [CutComponent.whole S.molecule.data.incidence][0]? =
      some (CutComponent.whole S.molecule.data.incidence) from rfl),
      CutMolecule.optional_of_ne _ hTne, base.legacyState_univ, hrem]
    simp
  have hlegal₀ : CutMolecule.LegalCut [CutComponent.whole S.molecule.data.incidence] 0
      (TopMolecule.topAtoms S.molecule.data) :=
    ⟨CutComponent.whole S.molecule.data.incidence, rfl, Finset.subset_univ _⟩
  obtain ⟨hnative, hfold⟩ := legal_and_foldl_legacyCuts base hN hC tree
    (NativeRealizes.root N hN d) [] (CutMolecule.optional
      (CutComponent.remainderOf S.molecule.data.incidence S.molecule.data.belowTopAtoms)) hNne
  have hfoldAll : (topCuts base hN hC tree).foldl
      (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2) [CutComponent.whole S.molecule.data.incidence] =
      topLeaves base hN hC tree ++ CutMolecule.optional
        (CutComponent.remainderOf S.molecule.data.incidence S.molecule.data.belowTopAtoms) := by
    unfold topCuts
    rw [List.foldl_cons, hfirst]
    exact hfold
  obtain ⟨hdownLegal, hdownRun⟩ := proposition1217Run.run_ofCuts
    (Definition73RealAssociatedVariables d S.molecule.data.incidence) run
    (topLeaves base hN hC tree) restriction
  rw [hstart] at hdownLegal hdownRun
  have hnil : CutMolecule.optional
      (CutComponent.remainderOf S.molecule.data.incidence run.remaining) = [] := by
    rw [hremaining]
    exact CutMolecule.optional_of_eq _ rfl
  rw [hnil, List.append_nil] at hdownRun
  rw [hwhole]
  refine ⟨?_, ?_⟩
  · apply CutList.legal_prependBranch
    · refine ⟨hlegal₀, ?_⟩
      rw [hfirst]
      exact hnative
    · rw [hfoldAll]
      exact hdownLegal
  · refine (CutList.run_prependBranch (topCuts base hN hC tree)
      (OperationTree.branchOfCuts S.molecule.data.incidence _ (run.steps.map Prod.snd)
        (topLeaves base hN hC tree).length) _).trans ?_
    change (OperationTree.branchOfCuts S.molecule.data.incidence _ (run.steps.map Prod.snd)
      (topLeaves base hN hC tree).length).run
        ⟨(topCuts base hN hC tree).foldl (fun mol ia => CutMolecule.cutAt mol ia.1 ia.2)
          [CutComponent.whole S.molecule.data.incidence], restriction⟩ = _
    rw [hfoldAll]
    exact hdownRun

variable {ι : Type} [Fintype ι]
  (profileOf : Definition73RealAssociatedVariables d S.molecule.data.incidence → ι)

/-- **The tree of the DOWN word**: one splitting by the profile, then the
cutting sequence of the profile. -/
def downTree (trees : ι → Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run) :
    OperationTree S.molecule.data.incidence
      (Definition73RealAssociatedVariables d S.molecule.data.incidence) :=
  OperationTree.split (Fintype.card ι) (ProfileSplit.cases profileOf)
    fun j => profileSequence base hN hC (trees ((Fintype.equivFin ι).symm j)) run

theorem downTree_splitCertified (hprofile : ∀ p, MeasurableSet (profileOf ⁻¹' {p}))
    (trees : ι → Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run) :
    OperationTree.P818.SplitCertified (downTree base hN hC profileOf trees run) :=
  ⟨ProfileSplit.splitWellFormed profileOf, ProfileSplit.measurableSet_cases profileOf hprofile,
    fun _ => splitCertified_prependCuts _ (ofCuts_splitCertified _ _ _ _)⟩

/-- **The DOWN word (Definition 8.10)** on `S`: no original splitting and no
deletion; its single original branch keeps `S`, and its tree is `downTree`. -/
def downWord (hprofile : ∀ p, MeasurableSet (profileOf ⁻¹' {p}))
    (trees : ι → Section15NativeCutTree N.incidence d ⟨N, id⟩)
    (run : S.molecule.data.incidence.proposition1217Run) : Word S d where
  preSplit := OperationTree.leaf
  preSplit_noCut := trivial
  preSplit_certified := trivial
  target _ := S.molecule.data
  trace _ := ODeletionPrefix.done S.molecule.data S.molecule.wellFormed
  tree _ := downTree base hN hC profileOf trees run
  tree_certified _ := downTree_splitCertified base hN hC profileOf hprofile trees run

variable (hprofile : ∀ p, MeasurableSet (profileOf ⁻¹' {p}))
  (trees : ι → Section15NativeCutTree N.incidence d ⟨N, id⟩)
  (run : S.molecule.data.incidence.proposition1217Run)

/-- Every leaf is the branch of one profile. -/
theorem downWord_leaf_eq (leaf : Leaf (downWord base hN hC profileOf hprofile trees run)) :
    ∃ j : Fin (Fintype.card ι), leaf = ⟨OperationTree.Branch.leaf, OperationTree.Branch.split j
      (profileBranch base hN hC (trees ((Fintype.equivFin ι).symm j)) run)⟩ := by
  obtain ⟨β, b⟩ := leaf
  cases β
  cases b with
  | split j b' =>
      refine ⟨j, ?_⟩
      have hb := branch_eq_of_isCuttingSequence
        (profileSequence_isCuttingSequence base hN hC (trees ((Fintype.equivFin ι).symm j)) run)
        b' (profileBranch base hN hC (trees ((Fintype.equivFin ι).symm j)) run)
      subst hb
      rfl

/-- **Every leaf is legal** from the optional starting state of `S`. -/
theorem downWord_legal (hT : (TopMolecule.topAtoms S.molecule.data).Nonempty)
    (hNne : (Finset.univ : Finset N.incidence.Atom) ≠ ∅)
    (hstart : run.start = S.molecule.data.belowTopAtoms) (hremaining : run.remaining = ∅)
    (leaf : Leaf (downWord base hN hC profileOf hprofile trees run)) :
    leaf.2.Legal (initialState ((downWord base hN hC profileOf hprofile trees run).target leaf.1)) := by
  obtain ⟨j, rfl⟩ := downWord_leaf_eq base hN hC profileOf hprofile trees run leaf
  exact ⟨ProfileSplit.splitWellFormed profileOf,
    (profileBranch_legal_run base hN hC hT hNne _ run hstart hremaining _).1⟩

/-- **The final molecule of a leaf** is the legacy top block of its profile
followed by the DOWN pieces, and the leaf's cell lies in the fiber of that
profile. -/
theorem downWord_leaf_output (hT : (TopMolecule.topAtoms S.molecule.data).Nonempty)
    (hNne : (Finset.univ : Finset N.incidence.Atom) ≠ ∅)
    (hstart : run.start = S.molecule.data.belowTopAtoms) (hremaining : run.remaining = ∅)
    (leaf : Leaf (downWord base hN hC profileOf hprofile trees run)) :
    ∃ p : ι,
      outputMolecule (downWord base hN hC profileOf hprofile trees run) leaf =
          topLeaves base hN hC (trees p) ++ stepPieces S.molecule.data.incidence run.steps ∧
        ∀ x ∈ OperationTree.P818.Branch.cells leaf.2, profileOf x = p := by
  obtain ⟨j, rfl⟩ := downWord_leaf_eq base hN hC profileOf hprofile trees run leaf
  refine ⟨(Fintype.equivFin ι).symm j, ?_, ?_⟩
  · have h := (profileBranch_legal_run base hN hC hT hNne
      (trees ((Fintype.equivFin ι).symm j)) run hstart hremaining
      (Set.univ ∩ ProfileSplit.cases profileOf j)).2
    exact congrArg OperationTree.State.molecule h
  · intro x hx
    exact hx.1

/-- The leaves are as many as the profiles. -/
theorem downWord_card_leaf :
    Fintype.card (Leaf (downWord base hN hC profileOf hprofile trees run)) = Fintype.card ι := by
  have hconst : ∀ a : OperationTree.Branch
      (downWord base hN hC profileOf hprofile trees run).preSplit,
      Fintype.card (OperationTree.Branch
        ((downWord base hN hC profileOf hprofile trees run).tree a)) = Fintype.card ι := by
    intro a
    rw [OperationTree.P818.card_branch]
    change (∑ j : Fin (Fintype.card ι),
      (profileSequence base hN hC (trees ((Fintype.equivFin ι).symm j)) run).subCases) = _
    rw [Finset.sum_congr rfl fun j _ => OperationTree.subCases_eq_one_of_isCuttingSequence _
      (profileSequence_isCuttingSequence base hN hC (trees ((Fintype.equivFin ι).symm j)) run)]
    simp
  have hone : Fintype.card
      (OperationTree.Branch (downWord base hN hC profileOf hprofile trees run).preSplit) = 1 :=
    OperationTree.P818.card_branch _
  rw [Fintype.card_sigma, Finset.sum_congr rfl (fun a _ => hconst a), Finset.sum_const,
    Finset.card_univ, hone, one_smul]

/-- An initial-gain set is determined by its selected bottom ends. -/
theorem initialGainSet_ext {data : MoleculeData} {g g' : InitialGainSet data}
    (h : g.ends = g'.ends) : g = g' := by
  cases g
  cases g'
  cases h
  rfl

/-- No gain set is recomputed: the inherited gain set is `S`'s own. -/
theorem downWord_inheritedGain (leaf : Leaf (downWord base hN hC profileOf hprofile trees run)) :
    (inheritedGain (downWord base hN hC profileOf hprofile trees run) leaf :
      InitialGainSet S.molecule.data) = S.gain := by
  apply initialGainSet_ext
  ext x
  exact q1218_actual_initialGain_mem
    (ODeletionPrefix.done S.molecule.data S.molecule.wellFormed) S.gain x

/-- The deletion-free stage reader is the identity. -/
theorem downWord_stageMap
    (β : OperationTree.Branch (downWord base hN hC profileOf hprofile trees run).preSplit)
    (hfull : S.molecule.data.IsFull)
    (x : Definition73RealAssociatedVariables d S.molecule.data.incidence) :
    stageMap ((downWord base hN hC profileOf hprofile trees run).trace β) hfull x = x := by
  show (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull x) = x
  exact MeasurableEquiv.symm_apply_apply _ x

/-- A point of a leaf's support restriction is the chart image of a support
point of the input in the leaf's cell. -/
theorem downWord_mem_restriction {family : Family} {epsilon : ℝ}
    (input : QualifiedSourceInput S family d epsilon)
    (leaf : Leaf (downWord base hN hC profileOf hprofile trees run))
    {z : Definition73AllEdgeRealAssociatedVariables d S.molecule.data.incidence}
    (hz : z ∈ (goodnessContext input (downWord base hN hC profileOf hprofile trees run)
      leaf).restriction) :
    ∃ x, x ∈ input.support ∧ x ∈ OperationTree.P818.Branch.cells leaf.2 ∧
      z = definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full x := by
  obtain ⟨y, ⟨x, ⟨hxs, hxc⟩, rfl⟩, rfl⟩ := hz
  refine ⟨x, hxs, ?_, ?_⟩
  · have hcell := hxc.2
    rw [Set.mem_preimage, downWord_stageMap] at hcell
    exact hcell
  · rw [downWord_stageMap]
    rfl

/-- The original-input carrier used to call GAIN's once-gain ledger; its link
factor is never read by `GainPaidOnce`. -/
def ledgerInput {family : Family} {epsilon : ℝ} (input : QualifiedSourceInput S family d epsilon) :
    Proposition97Blueprint.SourceInput S d epsilon where
  dimension := input.dimension
  full := input.full
  lowest := input.lowest
  labels := input.labels
  tau := input.tau
  fA := input.fA
  initialLinks := AdmissibleInitialLinkFactor.ofBoundary S.molecule.wellFormed input.labels
    epsilon fun _ => InitialLinkBoundaryConvention.near
  presentations := input.presentations

/-- **The once-only gain ledger on every leaf**, from GAIN's
`gainPaidOnce_of_legal`. -/
theorem downWord_paidOnce {family : Family} {epsilon : ℝ}
    (input : QualifiedSourceInput S family d epsilon)
    (hT : (TopMolecule.topAtoms S.molecule.data).Nonempty)
    (hNne : (Finset.univ : Finset N.incidence.Atom) ≠ ∅)
    (hstart : run.start = S.molecule.data.belowTopAtoms) (hremaining : run.remaining = ∅)
    (leaf : Leaf (downWord base hN hC profileOf hprofile trees run)) :
    GainPaidOnce (epsilon := epsilon) (downWord base hN hC profileOf hprofile trees run) leaf :=
  Proposition97Blueprint.gainPaidOnce_of_legal (ledgerInput input) _ leaf
    (downWord_legal base hN hC profileOf hprofile trees run hT hNne hstart hremaining leaf)

end DownWord

end
end Boltzmann.Estimates.Section15QuantitativeTree
