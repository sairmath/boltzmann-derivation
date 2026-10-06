module

public import Boltzmann.Estimates.Prop97ActualRecLargeMarkedOriginalRun
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamily
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileGainLedger

/-!
# The same marked tally's actual certified physical charge refinement

The supplied marked tally is fixed before physical data and supports are
read. Map that recorded tally to its genuine general free carrier once,
then consume the certified finite-Ov/profile refinement once. Raw 33A
credit survives as actual corrected-good positions or the exact full final
bad family. Every branch keeps the same Four and physical original owner
certificate, including empty cells. This charge packet is not a completed
Choice13/gain or global Output certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Refine the supplied marked program's same actual free tally. The phase
and chronological support laws are physical input qualifications, not a
uniform-goodness or count premise. The entire final owner family is retained;
no original-layer completion or Gamma component cap is asserted here. -/
theorem q97_actual_marked_free_same_tally_profile_charge_of_arbitrary_support
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (L : ℕ) (lowest : data.layers.bounds.ellLo = 1)
    (highest : data.layers.bounds.ellHi ≤ L) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let toy := (data.toyCutOutput wf Y true).incidence
    let F := generalCutOutputData data wf Y true
    ∀ T : toy.proposition1217Tally, T.start = Finset.univ →
      let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
      ∀ (d : ℕ) (D : data.incidence.SplittingData d),
      let nativeD := p1218_actual_output_splittingData data wf Y true D
      ∀ (support : Set (Definition94Variables d F.incidence))
        (gain : InitialGainSet F)
        (_phase : ∀ z ∈ support, ∀ e f,
          F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
        (_monotone : TimeMonotone F.incidence support),
      let ctx : GoodnessContext d F.incidence :=
        ⟨nativeD.eps, support, F.links, F.layers⟩
      ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
        tree.subCases ≤ 8 ^ data.incidence.atomCount ∧
        OperationTree.P818.SplitCertified tree ∧
        ∀ branch : tree.Branch,
          let output := branch.run ⟨q1217TallyComponents actualT, support⟩
          let outputCtx : GoodnessContext d F.incidence :=
            { ctx with restriction := output.restriction }
          let good := (q1217ActualRefinementGoodPositions gain ctx output).card
          let bad := (q1217FinalBadIndices F gain outputCtx output.molecule).card
          branch.Legal ⟨q1217TallyComponents actualT, support⟩ ∧
          output.molecule.Sound ∧ output.restriction ⊆ support ∧
          (∀ Z ∈ output.molecule, Z.IsElementary) ∧
          GoodnessContext.fourCount output.molecule = T.fourCount ∧
          T.toproposition1217Run.thirtyThreeACount ≤ good + bad ∧
          q97ActualProfileOwnerFamily data wf Y D nativeD.eps gain output ∧
          (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) ∧
          (∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Z,
            (q1217TallyComponents actualT)[j]? = some Z →
            InitialGainGoodness.Component.IsGood gain ctx
              ((q1217TallyComponents actualT).take j) Z →
            ∃ Z', output.molecule[index j]? = some Z' ∧
              InitialGainGoodness.Component.IsGood gain outputCtx
                (output.molecule.take (index j)) Z') ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents actualT, ∅⟩).card ≤
            (q1217ActualRefinementChargedPositions gain ctx
              ⟨output.molecule, ∅⟩).card ∧
          proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ≤
            proposition1217Gain d (good + bad) (GoodnessContext.fourCount output.molecule) := by
  intro Y toy F T start actualT d D nativeD support gain phase monotone ctx
  have regular := data.incidence.isRegular_of_isFull full
  have convex := q97_actual_marked_thin_union_parent_convex data.incidence
    data.layers R empty ordered lower upper X
  obtain ⟨mappedStart, _mappedSteps, mappedFour, _mappedB, _mapped44, mappedA⟩ :=
    q97_actual_marked_general_free_tally_readback data wf R empty ordered lower upper X T
  have actualStart : actualT.start = Finset.univ := by
    rw [mappedStart, start, Finset.map_univ_equiv]
  have wfF := generalCutOutputData_wellFormed data wf Y true
  have regularF := generalCutOutputData_isRegular data wf Y regular true
  have initialCredit := q97_actual_structural_thirtyThreeA_count_le_initial_charge
    wfF.linePathWellFormed wfF.parentAcyclic regularF gain actualT ctx
  rw [mappedA] at initialCredit
  obtain ⟨tree, cost, certified, outputs⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners_and_empty_charges_of_arbitrary_support
      data wf regular full noTwo forest Y convex D L lowest highest
      support gain phase monotone actualT actualStart
  let atoms := generalCutOutputAtomEquiv data wf Y true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  have injective : Function.Injective decode :=
    fun _ _ same => atoms.injective (Subtype.ext same)
  have atomCount : Fintype.card F.incidence.Atom ≤ data.incidence.atomCount := by
    have originalCard : Fintype.card data.incidence.Atom = data.incidence.atomCount := Identity.card
    exact (Fintype.card_le_of_injective decode injective).trans_eq originalCard
  have originalCost : tree.subCases ≤ 8 ^ data.incidence.atomCount :=
    cost.trans (Nat.pow_le_pow_right (by norm_num) atomCount)
  refine ⟨tree, originalCost, certified, ?_⟩
  intro branch output outputCtx good bad
  obtain ⟨legal, sound, subset, elementary, four, charges, packet,
    emptyCharges⟩ := outputs branch
  obtain ⟨⟨⟨_dense, kept⟩, origins⟩, owners⟩ := packet
  have chargeSplit := q1217_actual_refinement_charge_count_bound gain ctx output
  have count : T.toproposition1217Run.thirtyThreeACount ≤ good + bad :=
    initialCredit.trans (charges.trans chargeSplit)
  have actualFour : GoodnessContext.fourCount output.molecule = T.fourCount :=
    four.trans mappedFour
  refine ⟨legal, sound, subset, elementary, actualFour, count,
    owners, origins, kept, emptyCharges, ?_⟩
  unfold proposition1217Gain
  rw [actualFour]
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr count)
      (div_nonneg (upsilon_pos d).le (by norm_num))) _


theorem q97_actual_marked_free_same_tally_profile_charge
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (forest : ∀ layer, data.ExactLayerClusterGraphIsForest wf layer)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (L : ℕ) (lowest : data.layers.bounds.ellLo = 1)
    (highest : data.layers.bounds.ellHi ≤ L) :
    let Y := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let toy := (data.toyCutOutput wf Y true).incidence
    let F := generalCutOutputData data wf Y true
    ∀ T : toy.proposition1217Tally, T.start = Finset.univ →
      let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
      ∀ (d : ℕ) (D : data.incidence.SplittingData d),
      let nativeD := p1218_actual_output_splittingData data wf Y true D
      ∀ (support : Set (Definition94Variables d F.incidence))
        (_measurable : MeasurableSet support) (gain : InitialGainSet F)
        (_phase : ∀ z ∈ support, ∀ e f,
          F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
        (_monotone : TimeMonotone F.incidence support),
      let ctx : GoodnessContext d F.incidence :=
        ⟨nativeD.eps, support, F.links, F.layers⟩
      ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
        tree.subCases ≤ 8 ^ data.incidence.atomCount ∧
        OperationTree.P818.SplitCertified tree ∧
        ∀ branch : tree.Branch,
          let output := branch.run ⟨q1217TallyComponents actualT, support⟩
          let outputCtx : GoodnessContext d F.incidence :=
            { ctx with restriction := output.restriction }
          let good := (q1217ActualRefinementGoodPositions gain ctx output).card
          let bad := (q1217FinalBadIndices F gain outputCtx output.molecule).card
          branch.Legal ⟨q1217TallyComponents actualT, support⟩ ∧
          output.molecule.Sound ∧ output.restriction ⊆ support ∧
          MeasurableSet output.restriction ∧
          (∀ Z ∈ output.molecule, Z.IsElementary) ∧
          GoodnessContext.fourCount output.molecule = T.fourCount ∧
          T.toproposition1217Run.thirtyThreeACount ≤ good + bad ∧
          q97ActualProfileOwnerFamily data wf Y D nativeD.eps gain output ∧
          (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) ∧
          (∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Z,
            (q1217TallyComponents actualT)[j]? = some Z →
            InitialGainGoodness.Component.IsGood gain ctx
              ((q1217TallyComponents actualT).take j) Z →
            ∃ Z', output.molecule[index j]? = some Z' ∧
              InitialGainGoodness.Component.IsGood gain outputCtx
                (output.molecule.take (index j)) Z') ∧
          (q1217ActualRefinementChargedPositions gain ctx
            ⟨q1217TallyComponents actualT, ∅⟩).card ≤
            (q1217ActualRefinementChargedPositions gain ctx
              ⟨output.molecule, ∅⟩).card ∧
          proposition1217Gain d T.toproposition1217Run.thirtyThreeACount T.fourCount ≤
            proposition1217Gain d (good + bad) (GoodnessContext.fourCount output.molecule) := by
  intro Y toy F T start actualT d D nativeD support measurable gain phase monotone ctx
  obtain ⟨tree, cost, certified, outputs⟩ :=
    q97_actual_marked_free_same_tally_profile_charge_of_arbitrary_support
      data wf full noTwo forest R empty ordered lower upper X L lowest highest
      T start d D support gain phase monotone
  refine ⟨tree, cost, certified, ?_⟩
  intro branch output outputCtx good bad
  obtain ⟨legal, sound, subset, elementary, four, count, owners, origins, kept,
    emptyCharges, payment⟩ := outputs branch
  refine ⟨legal, sound, subset, ?_, elementary, four, count, owners, origins,
    kept, emptyCharges, payment⟩
  rw [OperationTree.P818.Branch.run_restriction]
  exact measurable.inter (OperationTree.P818.Branch.measurableSet_cells certified branch)

end
end Boltzmann.HardSphere
