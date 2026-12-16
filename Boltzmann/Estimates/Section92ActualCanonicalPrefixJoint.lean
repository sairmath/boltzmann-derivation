module

public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSource
public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback
public import Boltzmann.Estimates.ActualWordRestoredCanonicalClockSupport
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraph
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTransport
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderObservation
public import Boltzmann.Molecule.ActualSelectedOReadback
public import Boltzmann.Estimates.Section92ActualCoveredWordGaussianAmplitude
public import Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussian
public import Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussian

/-!
# The same original masked Q through its actual build prefix

The prefix continuation uses only the existing unweighted operator and its
literal kept or selected nodes. Original support and the same selected
parameter graph stay in the complete observable; original states are not
replaced by separately chosen readers. Kept readback is on each node's own
kernel at every supplied free state. Selected readback is pointwise only
where this original masked test supplies regular contact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualNativeFreeSpine
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualGeneralFreeFullness
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualNormalThreeAngularChart
open Section92ActualCoveredOriginalPlusSource Section92ActualWordCanonicalThreeFrameReadback
open ActualWordRestoredCanonicalClockSupport ActualODeletionPrefixClockBlock
open scoped ENNReal BigOperators

noncomputable section

/-- The literal current-spine unpaid speed product, used by the SAME
canonical native numerical step. -/
def nativeUnpaidSpeed {data : MoleculeData} {wf : data.WellFormed}
    {tree : ActualProfileCutTree.CutTree data wf}
    (spine : CoSpine tree) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) : ℝ :=
  ∏ atom ∈ Finset.univ \ selectedAtoms spine,
    (1 + ‖((canonicalFamily wf atom).incomingPhasePair state.1).1.2 -
      ((canonicalFamily wf atom).incomingPhasePair state.1).2.2‖)

/-- Every actual unpaid speed factor is positive and at least one. -/
theorem native_unpaid_speed_one {data : MoleculeData} {wf : data.WellFormed}
    {tree : ActualProfileCutTree.CutTree data wf}
    (spine : CoSpine tree) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence) :
    1 ≤ nativeUnpaidSpeed spine dimension state :=
  Finset.one_le_prod₀ (fun _ _ => le_add_of_nonneg_right (norm_nonneg _))

theorem native_unpaid_speed_after_kept_le
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection)
    (free : ActualProfileCutTree.CutTree
      (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (next : CoSpine free) (dimension : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, state ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    nativeUnpaidSpeed next dimension
        (ActualNativeKeptFreeReadback.freeReader data wf selection dimension state) ≤
      nativeUnpaidSpeed (.kept selection step free next) dimension state := by
  let e := ActualProfileCutTree.P818.outputAtomEmbedding data wf selection true
  let inventory := (Finset.univ \ selectedAtoms next).map e
  have subset : inventory ⊆
      Finset.univ \ selectedAtoms (.kept selection step free next) := by
    intro original member
    obtain ⟨atom, unpaid, rfl⟩ := Finset.mem_map.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro selected
    change e atom ∈ (selectedAtoms next).map e at selected
    obtain ⟨other, paid, same⟩ := Finset.mem_map.mp selected
    have sameAtom : other = atom := e.injective same
    exact (Finset.mem_sdiff.mp unpaid).2 (sameAtom ▸ paid)
  calc
    _ = ∏ atom ∈ inventory,
        (1 + ‖((canonicalFamily wf atom).incomingPhasePair state.1).1.2 -
          ((canonicalFamily wf atom).incomingPhasePair state.1).2.2‖) := by
      dsimp only [nativeUnpaidSpeed, inventory]
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro atom _
      exact congrArg (fun r : ℝ => 1 + r)
        (Section92ActualCanonicalOriginalHeadSpeed.actual_free_reader_incoming_relative_norm
          data wf selection dimension epsilon state regular atom)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ subset
      (fun _ _ => zero_le_one.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (fun _ _ _ => le_add_of_nonneg_right (norm_nonneg _))

-- This literal factorization keeps the still-unpaid tail before paying
-- the canonical head flux.  No division by flux is used.
theorem native_unpaid_speed_factor_kept_singleton
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (step : KeptStep data wf (Finset.univ.erase site))
    (free : ActualProfileCutTree.CutTree
      (generalCutOutputData data wf (Finset.univ.erase site) true)
      (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true))
    (next : CoSpine free) (dimension : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension data.incidence)
    (regular : ∀ atom, state ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    nativeUnpaidSpeed (.kept (Finset.univ.erase site) step free next) dimension state =
      (1 + ‖((canonicalFamily wf site).incomingPhasePair state.1).1.2 -
        ((canonicalFamily wf site).incomingPhasePair state.1).2.2‖) *
      nativeUnpaidSpeed next dimension
        (ActualNativeKeptFreeReadback.freeReader data wf (Finset.univ.erase site) dimension state) := by
  let e := ActualProfileCutTree.P818.outputAtomEmbedding data wf (Finset.univ.erase site) true
  let inventory := (Finset.univ \ selectedAtoms next).map e
  have imageDifferent : ∀ atom, e atom ≠ site := by
    intro atom same
    have member := (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
    change decide (e atom ∈ Finset.univ.erase site) = true at member
    have belongs : e atom ∈ Finset.univ.erase site := of_decide_eq_true member
    exact (Finset.mem_erase.mp belongs).1 same
  have siteNot : site ∉ inventory := by
    intro member
    obtain ⟨atom, _, same⟩ := Finset.mem_map.mp member
    exact imageDifferent atom same
  have atoms : Finset.univ \ selectedAtoms (.kept (Finset.univ.erase site) step free next) =
      insert site inventory := by
    ext atom
    change atom ∈ Finset.univ \ (selectedAtoms next).map e ↔ atom ∈ insert site inventory
    by_cases atHead : atom = site
    · subst atom
      have notSelected : site ∉ (selectedAtoms next).map e := by
        intro member
        obtain ⟨other, _, same⟩ := Finset.mem_map.mp member
        exact imageDifferent other same
      simp only [Finset.mem_sdiff, Finset.mem_univ, notSelected, not_false_eq_true,
        and_self, Finset.mem_insert, true_or]
    · obtain ⟨child, same⟩ :=
        (ActualProfileCutTree.P818.outputAtomEmbedding_mem_iff data wf
          (Finset.univ.erase site) true atom).mpr
          (by simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using
            (show decide (atom ≠ site) = true from decide_eq_true atHead))
      subst atom
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, inventory]
      change (e child ∉ (selectedAtoms next).map e) ↔
        e child = site ∨ e child ∈ (Finset.univ \ selectedAtoms next).map e
      simp only [Finset.mem_map' e, Finset.mem_sdiff, Finset.mem_univ, true_and,
        imageDifferent child, false_or]
  rw [nativeUnpaidSpeed, atoms, Finset.prod_insert siteNot]
  congr 1
  dsimp only [nativeUnpaidSpeed, inventory]
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro atom _
  exact (congrArg (fun r : ℝ => 1 + r)
    (Section92ActualCanonicalOriginalHeadSpeed.actual_free_reader_incoming_relative_norm
      data wf (Finset.univ.erase site) dimension epsilon state regular atom)).symm

theorem own_unit_kernel_gaussian_inventory_step
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection)
    (freeTree : ActualProfileCutTree.CutTree
      (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (next : CoSpine freeTree) (dimension : ℕ) (epsilon gamma : ℝ)
    (gammaNonnegative : 0 ≤ gamma) (C : ℝ≥0∞)
    (U : Definition73AllEdgeRealAssociatedVariables dimension data.incidence → ℝ≥0∞)
    (supported : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent,
      U parent ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeed (.kept selection step freeTree next) dimension parent))
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData data wf selection true).incidence)
    (unit : ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData data wf selection false).incidence epsilon) *
        step.kernel full dimension epsilon free Set.univ ≤ 1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData data wf selection false).incidence epsilon) *
        (∫⁻ parent, U parent ∂step.kernel full dimension epsilon free) ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
          ‖(free.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeed next dimension free) := by
  let D : ℝ≥0∞ := (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next dimension free)
  have bounded : ∀ᵐ parent ∂step.kernel full dimension epsilon free, U parent ≤ D := by
    filter_upwards [step.ae_kernel_freeReader full dimension epsilon free] with parent read
    by_cases nonzero : U parent ≠ 0
    · have contacts := supported parent nonzero
      have energy := Section92ActualOriginalPrefixBottomEnergy.actual_node_free_bottom_energy_le_of_cases data wf full
          (MixedFixedRootComposition.Blocks.PeelNode.ofKept selection step) (Or.inl ⟨selection, step, rfl⟩)
            epsilon parent contacts
      have inventory := native_unpaid_speed_after_kept_le data wf selection step freeTree next
        dimension epsilon parent contacts
      dsimp only [MixedFixedRootComposition.Blocks.PeelNode.ofKept] at energy
      rw [read] at energy inventory
      have exponential : Real.exp (-gamma *
          ∑ edge ∈ data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2) ≤
          Real.exp (-gamma *
            ∑ edge ∈ (generalCutOutputData data wf selection true).incidence.bottomEndEdges,
              ‖(free.1 edge).2‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_mul] using neg_le_neg
          (mul_le_mul_of_nonneg_left energy gammaNonnegative)
      exact (previous parent).trans
        ((ENNReal.div_le_div_right
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal exponential)) _).trans
          (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal inventory) _))
    · rw [not_ne_iff.mp nonzero]
      exact bot_le
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData data wf selection false).incidence epsilon) *
          (∫⁻ _, D ∂step.kernel full dimension epsilon free) :=
      mul_le_mul' le_rfl (lintegral_mono_ae bounded)
    _ = D * (ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData data wf selection false).incidence epsilon) *
          step.kernel full dimension epsilon free Set.univ) := by
      rw [lintegral_const]
      ac_rfl
    _ ≤ D := (mul_le_mul' le_rfl unit).trans_eq (mul_one D)

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The literal Covered source under its SAME original word cell and
fixed-theta parameter graph. Its original support and single gain stay. -/
def coveredGraphOriginalTest (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (allEdgeCell output leaf).indicator fun original =>
    if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations then
      coveredPlusPayload p hd two f0 finite input original else 0

/-- The actual deletion restoration of this same graph-masked source. -/
def coveredGraphRestoredTest (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    (coveredGraphOriginalTest p hd two f0 finite output leaf no33B choices orientations theta)

private theorem measurable_original_graph_test
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredGraphOriginalTest p hd two f0 finite output leaf no33B
      choices orientations theta) := by
  have graph : MeasurableSet
      {original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  exact ((measurable_coveredPlusPayload p hd two f0 finite input beta q ell before highest).ite
    graph measurable_const).indicator (measurableSet_allEdgeCell output leaf)

private theorem original_graph_test_eq_masked
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) :
    coveredGraphOriginalTest p hd two f0 finite output leaf no33B choices orientations theta =
      (allEdgeCell output leaf).indicator
        (((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support).indicator fun original =>
          if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
              wordReadbackGraph output leaf no33B choices orientations input.presentations then
            ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) else 0) := by
  funext original
  classical
  simp only [coveredGraphOriginalTest, coveredPlusPayload, Set.indicator_apply]
  split_ifs <;> rfl

/-- Nonzero of the actual test PRODUCES regularity of its same restored
target; this is not a qualification supplied at a fixed angular fiber. -/
theorem covered_graph_restored_nonzero_regular
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta state ≠ 0) :
    ∀ atom, state ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon := by
  have measurableTest := measurable_original_graph_test p hd two f0 finite output leaf no33B
    choices orientations theta beta q ell before highest
  have mask := original_graph_test_eq_masked p hd two f0 finite output leaf no33B
    choices orientations theta
  rw [mask] at measurableTest
  unfold coveredGraphRestoredTest at nonzero
  rw [mask] at nonzero
  exact (restored_masked_payload_actual_clock_support output leaf no33B 0 schedule
    (fun original =>
      if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) else 0)
    state measurableTest nonzero).1

private theorem kept_lift_joint_readback {data : MoleculeData} {wf : data.WellFormed}
    {selection : Finset data.incidence.Atom} (step : KeptStep data wf selection)
    (full : data.IsFull) (dimension : ℕ) (epsilon : ℝ) (scalar : ℝ≥0∞)
    (current : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData data wf selection true).incidence)
    (W : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData data wf selection true).incidence →
      Definition73AllEdgeRealAssociatedVariables dimension data.incidence → ℝ≥0∞) :
    (∫⁻ original, W scalar (ActualNativeKeptFreeReadback.freeReader data wf selection dimension
        original) original ∂step.kernel full dimension epsilon current) =
      ∫⁻ original, W scalar current original ∂step.kernel full dimension epsilon current := by
  apply lintegral_congr_ae
  filter_upwards [step.ae_kernel_freeReader full dimension epsilon current] with original reader
  rw [reader]

theorem selected_c_restore_reader
    (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ)
    (current : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (Finset.univ.erase site) true).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d)
    (regular : ∀ atom, ActualNormalCStepAngular.restore data wf site full kind shape
        geometry epsilon current theta ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    ActualNativeKeptFreeReadback.freeReader data wf (Finset.univ.erase site) d
      (ActualNormalCStepAngular.restore data wf site full kind shape geometry epsilon
        current theta) = current := by
  have diagonal := originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed
      (Finset.univ.erase site) d (canonicalFamily wf) epsilon _ regular
  cases geometry with
  | inl first =>
      exact ActualTopCFreeBottom.actualFreeReader_restore_of_diagonal data wf site full kind shape
        first.val first.property (canonicalFamily wf) epsilon current theta diagonal
  | inr last =>
      exact ActualNormalCFreeReadback.actualFreeReader_restore_of_diagonal data wf site full kind
        shape last.val last.property
        (ActualNormalCBottomAngular.chosenPresentations data wf site full kind shape
          (canonicalFamily wf)) epsilon current theta.1 theta.2.1 theta.2.2 diagonal

private theorem supported_reader_congr {X Y : Type*}
    (regular : Y → Prop) (W : X → Y → ℝ≥0∞)
    (support : ∀ current original, W current original ≠ 0 → regular original)
    (reader : Y → X) (current : X) (original : Y)
    (readback : regular original → reader original = current) :
    W (reader original) original = W current original := by
  by_cases inside : regular original
  · rw [readback inside]
  · have left : W (reader original) original = 0 := by
      by_contra nonzero
      exact inside (support _ _ nonzero)
    have right : W current original = 0 := by
      by_contra nonzero
      exact inside (support _ _ nonzero)
    rw [left, right]

private theorem regular_of_remainder_heq {target : MoleculeData}
    {R₁ R₂ : MixedFixedRootComposition.Blocks.FreeRemainder target}
    (sameR : R₁ = R₂)
    (state₁ : Definition73AllEdgeRealAssociatedVariables d R₁.data.incidence)
    (state₂ : Definition73AllEdgeRealAssociatedVariables d R₂.data.incidence)
    (sameState : HEq state₁ state₂) (epsilon : ℝ)
    (regular : ∀ atom, state₂ ∈
      (canonicalFamily R₂.wf atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, state₁ ∈ (canonicalFamily R₁.wf atom).definition73RegularContactStateSet epsilon := by
  cases sameR
  cases sameState
  exact regular

private theorem actual_prefix_regular
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (originalRegular : ∀ atom, state ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon) :
    ∀ n, n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length →
      ∀ atom, actualBuildPrefixState output leaf no33B n d state ∈
        (canonicalFamily (actualBuildPrefixFreeRemainder output leaf no33B n).wf atom).definition73RegularContactStateSet
          p.epsilon
  | 0, _ => by
      rw [(actual_build_prefix_zero output leaf no33B).2 d state]
      exact originalRegular
  | n + 1, bound => by
      obtain ⟨node, sameR, _nodeCases, _spine, readback⟩ :=
        actual_build_prefix_head output leaf no33B n bound
      let R := actualBuildPrefixFreeRemainder output leaf no33B n
      have parentRegular := actual_prefix_regular output leaf no33B state originalRegular n
        (by omega)
      have freeRegular := ActualRawTerminalFreeDescent.freeReader_regularContact R.data R.wf
        node.selection d p.epsilon (actualBuildPrefixState output leaf no33B n d state)
        (canonicalFamily R.wf) (canonicalFamily (R.peel node.selection).wf) parentRegular
      exact regular_of_remainder_heq sameR
        (actualBuildPrefixState output leaf no33B (n + 1) d state)
        (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection d
          (actualBuildPrefixState output leaf no33B n d state))
        (readback d state) p.epsilon freeRegular


/-- The literal Native weighted-Q on its SAME original support, word cell
and fixed-theta graph. The single original gain is unchanged. -/
def coveredWeightedGraphOriginalTest
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (allEdgeCell output leaf).indicator fun original =>
    if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations then
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
        p hd two f0 finite input beta original else 0

/-- The actual word restoration of that same weighted source. -/
def coveredWeightedGraphRestoredTest
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    (coveredWeightedGraphOriginalTest p hd two f0 finite output leaf no33B choices orientations
      theta beta)

private theorem measurable_weighted_original_graph_test
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredWeightedGraphOriginalTest p hd two f0 finite output leaf no33B
      choices orientations theta beta) := by
  have graph : MeasurableSet
      {original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  exact ((Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).ite graph measurable_const).indicator
      (measurableSet_allEdgeCell output leaf)

/-- The literal weighted original graph test keeps its original qualified support mask. -/
theorem weighted_original_graph_test_eq_masked
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta : ℝ) :
    coveredWeightedGraphOriginalTest p hd two f0 finite output leaf no33B choices orientations
        theta beta =
      (allEdgeCell output leaf).indicator
        (((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support).indicator fun original =>
          if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
              wordReadbackGraph output leaf no33B choices orientations input.presentations then
            ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) *
              ENNReal.ofReal (Real.exp ((beta / 5) *
                ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                  ‖(original.1 edge).2‖ ^ 2)) else 0) := by
  funext original
  classical
  simp only [coveredWeightedGraphOriginalTest,
    Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload,
    coveredPlusPayload, Set.indicator_apply]
  split_ifs <;> simp only [zero_mul]

theorem covered_weighted_graph_restored_nonzero_regular
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta state ≠ 0) :
    ∀ atom, state ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon := by
  have measurableTest := measurable_weighted_original_graph_test p hd two f0 finite output leaf
    no33B choices orientations theta beta q ell before highest
  have mask := weighted_original_graph_test_eq_masked p hd two f0 finite output leaf no33B
    choices orientations theta beta
  rw [mask] at measurableTest
  unfold coveredWeightedGraphRestoredTest at nonzero
  rw [mask] at nonzero
  exact (restored_masked_payload_actual_clock_support output leaf no33B 0 schedule
    (fun original =>
      if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
              ‖(original.1 edge).2‖ ^ 2)) else 0)
    state measurableTest nonzero).1

private theorem covered_weighted_graph_restored_nonzero_clock
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta state ≠ 0) :
    ∀ atom, state.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) - 1) *
          (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) *
          (input.tau.1 : ℝ)) := by
  have measurableTest := measurable_weighted_original_graph_test p hd two f0 finite output leaf
    no33B choices orientations theta beta q ell before highest
  have mask := weighted_original_graph_test_eq_masked p hd two f0 finite output leaf no33B
    choices orientations theta beta
  rw [mask] at measurableTest
  unfold coveredWeightedGraphRestoredTest at nonzero
  rw [mask] at nonzero
  exact (restored_masked_payload_actual_clock_support output leaf no33B 0 schedule
    (fun original =>
      if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
              ‖(original.1 edge).2‖ ^ 2)) else 0)
    state measurableTest nonzero).2.1

/-- The literal continuation package for the actual prefix recursion. The
lift carries the ORIGINAL whole observable, never a new kernel. -/
structure CPSAt {target : MoleculeData} (dimension : ℕ)
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (S : CoSpineOn R.data R.wf) where
  choices : Choices S.2
  theta : Angles S.2 dimension
  lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) →
    ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence → ℝ≥0∞

def CPSAt.reindexSpine {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S S' : CoSpineOn R.data R.wf}
    (same : S = S') : CPSAt dimension R S → CPSAt dimension R S' := by
  cases same
  exact id

def CPSAt.undoRemainderCast {target : MoleculeData} {dimension : ℕ}
    {R' R : MixedFixedRootComposition.Blocks.FreeRemainder target} (same : R' = R)
    (S' : CoSpineOn R'.data R'.wf) :
    CPSAt dimension R
        (Eq.mp (congrArg (fun R : MixedFixedRootComposition.Blocks.FreeRemainder target =>
          CoSpineOn R.data R.wf) same) S') → CPSAt dimension R' S' := by
  cases same
  exact id

theorem CPSAt.reindexSpine_lift {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S S' : CoSpineOn R.data R.wf}
    (same : S = S') (current : CPSAt dimension R S)
    (F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞) (state : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) :
    (current.reindexSpine same).lift F scalar state = current.lift F scalar state := by
  cases same
  rfl

def CPSAt.afterKept {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩) :
    CPSAt dimension (R.peel selection) next where
  choices := current.choices
  theta := current.theta
  lift F scalar state :=
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F scalar parent ∂step.kernel R.full dimension epsilon state

def CPSAt.afterSelectedO {target child : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩) :
    CPSAt dimension (R.peel (Finset.univ.erase deletion.site.atom)) next where
  choices := current.choices.2
  theta := current.theta.2
  lift F scalar state := current.lift F
    (flux deletion current.choices.1 state current.theta.1 * scalar)
    (restore deletion current.choices.1 epsilon state current.theta.1)

def CPSAt.afterSelectedC {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩) :
    CPSAt dimension (R.peel (Finset.univ.erase site)) next where
  choices := current.choices.2
  theta := current.theta.2
  lift F scalar state := current.lift F
    (ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape current.choices.1
      state current.theta.1 * scalar)
    (ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape current.choices.1
      epsilon state current.theta.1)

def CPSAt.JointMeasurable {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R S) : Prop :=
  ∀ F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞,
    Measurable (fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables dimension target.incidence => F obs.1 obs.2) →
      Measurable (fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
          current.lift F obs.1 obs.2)

private theorem CPSAt.afterKept_measurable {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterKept R selection step next epsilon).JointMeasurable := by
  intro F hF
  let X := Definition73AllEdgeRealAssociatedVariables dimension
    (generalCutOutputData R.data R.wf selection true).incidence
  let Y := Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence
  let K : Kernel X Y := step.kernel R.full dimension epsilon
  let lifted : Kernel (ℝ≥0∞ × X) Y := K.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel lifted := by
    dsimp only [lifted, K]
    infer_instance
  have hBody : Measurable (fun point : (ℝ≥0∞ × X) × Y =>
      current.lift F point.1.1 point.2) :=
    (hcurrent F hF).comp (measurable_fst.fst.prodMk measurable_snd)
  have integral : Measurable (fun obs : ℝ≥0∞ × X =>
      ∫⁻ parent, current.lift F obs.1 parent ∂K obs.2) := by
    simpa only [lifted, Kernel.comap_apply] using
      (hBody.lintegral_kernel_prod_right' (κ := lifted))
  change Measurable (fun obs : ℝ≥0∞ × X =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      ∫⁻ parent, current.lift F obs.1 parent ∂K obs.2)
  exact measurable_const.mul integral

private theorem CPSAt.afterSelectedO_measurable {target child : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterSelectedO R deletion shape next epsilon).JointMeasurable := by
  intro F hF
  let X := Definition73AllEdgeRealAssociatedVariables dimension
    (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) true).incidence
  have pairMeasurable : Measurable (fun obs : ℝ≥0∞ × X => (obs.2, current.theta.1)) :=
    measurable_snd.prodMk measurable_const
  have fluxMeasurable := (measurable_flux deletion current.choices.1).comp pairMeasurable
  have restoreMeasurable :=
    (measurable_restore deletion current.choices.1 epsilon).comp pairMeasurable
  exact (hcurrent F hF).comp ((fluxMeasurable.mul measurable_fst).prodMk restoreMeasurable)

private theorem CPSAt.afterSelectedC_measurable {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (hcurrent : current.JointMeasurable) :
    (current.afterSelectedC R site kind shape next epsilon).JointMeasurable := by
  intro F hF
  let X := Definition73AllEdgeRealAssociatedVariables dimension
    (generalCutOutputData R.data R.wf (Finset.univ.erase site) true).incidence
  have pairMeasurable : Measurable (fun obs : ℝ≥0∞ × X => (obs.2, current.theta.1)) :=
    measurable_snd.prodMk measurable_const
  have fluxMeasurable := (ActualNormalCStepAngular.measurable_flux R.data R.wf site R.full kind
    shape current.choices.1).comp pairMeasurable
  have restoreMeasurable := (ActualNormalCStepAngular.measurable_restore R.data R.wf site R.full
    kind shape current.choices.1 epsilon).comp pairMeasurable
  exact (hcurrent F hF).comp ((fluxMeasurable.mul measurable_fst).prodMk restoreMeasurable)

def CPSAt.Zero {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R S) : Prop :=
  ∀ scalar state, current.lift (fun _ _ => 0) scalar state = 0

def CPSAt.Joint {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R S)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) : Prop :=
  ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞,
    ∀ scalar state,
      current.lift (fun b original => Q original * H b (reader original) original) scalar state =
        current.lift (fun b original => Q original * H b state original) scalar state

/-- Nonzero lift support follows from this same current's zero and joint certificates. -/
theorem CPSAt.support {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R S) (zero : current.Zero)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader)
    (regular : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence → Prop)
    (originalSupport : ∀ original, Q original ≠ 0 → regular (reader original))
    (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞) (state : Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (nonzero : current.lift (fun b original => Q original * H b original) scalar state ≠ 0) :
    regular state := by
  by_contra outside
  have gate : (fun b original => Q original * H b original) =
      (fun b original => Q original *
        (if regular (reader original) then H b original else 0)) := by
    funext b original
    by_cases hQ : Q original = 0
    · simp only [hQ, zero_mul]
    · rw [ite_eq_left (originalSupport original hQ)]
  have same := joint (fun b state original => if regular state then H b original else 0)
    scalar state
  rw [← gate] at same
  have vanishes : current.lift
      (fun b original => Q original * (if regular state then H b original else 0))
      scalar state = 0 := by
    simpa only [ite_eq_right outside, mul_zero] using zero scalar state
  exact nonzero (same.trans vanishes)

private theorem CPSAt.afterKept_zero {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (zero : current.Zero) : (current.afterKept R selection step next epsilon).Zero := by
  intro scalar state
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
    (∫⁻ parent, current.lift (fun _ _ => 0) scalar parent
      ∂step.kernel R.full dimension epsilon state) = 0
  have integralZero : (∫⁻ parent, current.lift (fun _ _ => 0) scalar parent
      ∂step.kernel R.full dimension epsilon state) = 0 := by
    calc
      _ = ∫⁻ _, (0 : ℝ≥0∞) ∂step.kernel R.full dimension epsilon state :=
        lintegral_congr (fun parent => zero scalar parent)
      _ = 0 := lintegral_zero
  rw [integralZero, mul_zero]

private theorem CPSAt.afterKept_joint {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader) :
    (current.afterKept R selection step next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension
        (reader original)) := by
  intro H scalar state
  dsimp only [CPSAt.afterKept]
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) * value)
  apply lintegral_congr_ae
  filter_upwards [step.ae_kernel_freeReader R.full dimension epsilon state] with parent readback
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension parent) original)
    scalar parent
  simpa only [readback] using same

private theorem CPSAt.afterSelectedO_zero {target child : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (zero : current.Zero) : (current.afterSelectedO R deletion shape next epsilon).Zero := by
  intro scalar state
  exact zero _ _

private theorem CPSAt.afterSelectedO_joint {target child : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (zero : current.Zero)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (joint : current.Joint Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedO R deletion shape next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase deletion.site.atom) dimension (reader original)) := by
  intro H scalar state
  let parent := restore deletion current.choices.1 epsilon state current.theta.1
  let b := flux deletion current.choices.1 state current.theta.1 * scalar
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase deletion.site.atom) dimension parent) original) b parent
  change current.lift
      (fun b original => Q original * H b
        (ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase deletion.site.atom) dimension (reader original)) original) b parent =
    current.lift (fun b original => Q original * H b state original) b parent
  refine same.trans ?_
  exact supported_reader_congr
    (fun parent => ∀ atom, parent ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (fun free parent => current.lift (fun b original => Q original * H b free original) b parent)
    (fun free parent nonzero => current.support zero Q reader joint
      (fun parent => ∀ atom, parent ∈
        (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) originalSupport
      (fun b original => H b free original) b parent nonzero)
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase deletion.site.atom) dimension) state parent
    (fun regular => ActualSelectedOReadback.freeReader_restore_of_original_regular deletion
      (canonicalFamily R.wf) current.choices.1 epsilon state current.theta.1 regular)

private theorem CPSAt.afterSelectedC_zero {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (zero : current.Zero) : (current.afterSelectedC R site kind shape next epsilon).Zero := by
  intro scalar state
  exact zero _ _

private theorem CPSAt.afterSelectedC_joint {target : MoleculeData}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAt d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (zero : current.Zero)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
    (joint : current.Joint Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedC R site kind shape next epsilon).Joint Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase site) d (reader original)) := by
  intro H scalar state
  let parent := ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape
    current.choices.1 epsilon state current.theta.1
  let b := ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape
    current.choices.1 state current.theta.1 * scalar
  have same := joint (fun b parent original => H b
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase site) d parent) original) b parent
  change current.lift
      (fun b original => Q original * H b
        (ActualNativeKeptFreeReadback.freeReader R.data R.wf
          (Finset.univ.erase site) d (reader original)) original) b parent =
    current.lift (fun b original => Q original * H b state original) b parent
  refine same.trans ?_
  exact supported_reader_congr
    (fun parent => ∀ atom, parent ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (fun free parent => current.lift (fun b original => Q original * H b free original) b parent)
    (fun free parent nonzero => current.support zero Q reader joint
      (fun parent => ∀ atom, parent ∈
        (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) originalSupport
      (fun b original => H b free original) b parent nonzero)
    (ActualNativeKeptFreeReadback.freeReader R.data R.wf
      (Finset.univ.erase site) d) state parent
    (fun regular => selected_c_restore_reader R.data R.wf site R.full kind shape
      current.choices.1 epsilon state current.theta.1 regular)

structure CPSAt.Good {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R S)
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence) : Prop where
  zero : current.Zero
  joint : current.Joint Q reader
  factor : ∀ F, originalIntegral F =
    unweighted S.2 current.choices R.full dimension epsilon current.theta
      (fun obs => current.lift F obs.1 obs.2)
  mono : ∀ F G, (∀ b original, F b original ≤ G b original) →
    ∀ scalar state, current.lift F scalar state ≤ current.lift G scalar state
  finite_mul : ∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar state,
    current.lift (fun b original => a * F b original) scalar state =
      a * current.lift F scalar state
  joint_measurable : current.JointMeasurable

private theorem CPSAt.good_reindex {target : MoleculeData} {dimension : ℕ}
    {R : MixedFixedRootComposition.Blocks.FreeRemainder target} {S S' : CoSpineOn R.data R.wf}
    (same : S = S') (current : CPSAt dimension R S)
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.reindexSpine same).Good epsilon originalIntegral Q reader := by
  cases same
  exact good

private theorem CPSAt.good_undoRemainderCast {target : MoleculeData} {dimension : ℕ}
    {R' R : MixedFixedRootComposition.Blocks.FreeRemainder target} (same : R' = R)
    (S' : CoSpineOn R'.data R'.wf)
    (current : CPSAt dimension R
      (Eq.mp (congrArg (fun R : MixedFixedRootComposition.Blocks.FreeRemainder target =>
        CoSpineOn R.data R.wf) same) S'))
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader' : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R'.data.incidence)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (sameRead : ∀ original, HEq (reader' original) (reader original))
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.undoRemainderCast same S').Good epsilon originalIntegral Q reader' := by
  cases same
  have readers : reader' = reader := funext (fun original => eq_of_heq (sameRead original))
  cases readers
  exact good

private theorem CPSAt.afterKept_good {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.afterKept R selection step next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension
        (reader original)) := by
  refine ⟨CPSAt.afterKept_zero R selection step next epsilon current good.zero,
    CPSAt.afterKept_joint R selection step next epsilon current Q reader good.joint, ?_, ?_, ?_,
    CPSAt.afterKept_measurable R selection step next epsilon current good.joint_measurable⟩
  · intro F
    exact (good.factor F).trans rfl
  · intro F G dominated scalar state
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      (∫⁻ parent, current.lift F scalar parent ∂step.kernel R.full dimension epsilon state) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      (∫⁻ parent, current.lift G scalar parent ∂step.kernel R.full dimension epsilon state)
    exact mul_le_mul_right (lintegral_mono (fun parent => good.mono F G dominated scalar parent)) _
  · intro a finiteA F scalar state
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      (∫⁻ parent, current.lift (fun b original => a * F b original) scalar parent
        ∂step.kernel R.full dimension epsilon state) =
      a * (ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
        (∫⁻ parent, current.lift F scalar parent ∂step.kernel R.full dimension epsilon state))
    calc
      _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
          (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
          (∫⁻ parent, a * current.lift F scalar parent
            ∂step.kernel R.full dimension epsilon state) :=
        congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal
          (definition73AssociatedEpsilonFactor dimension
            (generalCutOutputData R.data R.wf selection false).incidence epsilon) * value)
          (lintegral_congr (fun parent => good.finite_mul a finiteA F scalar parent))
      _ = _ := by
        rw [lintegral_const_mul' a (fun parent => current.lift F scalar parent) finiteA,
          mul_left_comm]

private theorem CPSAt.afterSelectedO_good {target child : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf) (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedO R deletion shape next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase deletion.site.atom) dimension (reader original)) := by
  refine ⟨CPSAt.afterSelectedO_zero R deletion shape next epsilon current good.zero,
    CPSAt.afterSelectedO_joint R deletion shape next epsilon current good.zero Q reader
      good.joint originalSupport, ?_, ?_, ?_,
    CPSAt.afterSelectedO_measurable R deletion shape next epsilon current good.joint_measurable⟩
  · intro F
    exact (good.factor F).trans rfl
  · intro F G dominated scalar state
    exact good.mono F G dominated _ _
  · intro a finiteA F scalar state
    exact good.finite_mul a finiteA F _ _

private theorem CPSAt.afterSelectedC_good {target : MoleculeData}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf) (epsilon : ℝ)
    (current : CPSAt d R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables d target.incidence →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    (current.afterSelectedC R site kind shape next epsilon).Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (Finset.univ.erase site) d (reader original)) := by
  refine ⟨CPSAt.afterSelectedC_zero R site kind shape next epsilon current good.zero,
    CPSAt.afterSelectedC_joint R site kind shape next epsilon current good.zero Q reader
      good.joint originalSupport, ?_, ?_, ?_,
    CPSAt.afterSelectedC_measurable R site kind shape next epsilon current good.joint_measurable⟩
  · intro F
    exact (good.factor F).trans rfl
  · intro F G dominated scalar state
    exact good.mono F G dominated _ _
  · intro a finiteA F scalar state
    exact good.finite_mul a finiteA F _ _

/-- One step of this SAME prefix factory, with the actual node's
kept or selected certificate. Only the existing after-operators are used;
all branch witnesses come from this node's real classification. -/
def CPSAt.afterActualNode {target : MoleculeData} {dimension : ℕ}
    (R : MixedFixedRootComposition.Blocks.FreeRemainder target)
    (node : MixedFixedRootComposition.Blocks.PeelNode R.data R.wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (nodeCases : ActualPrefixNodeCases R.data R.wf node)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    {after : CPSAt dimension (R.peel node.selection) next //
      after.Good epsilon originalIntegral Q
        (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
          node.selection dimension (reader original))} := by
  classical
  by_cases kept : ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection),
      node = MixedFixedRootComposition.Blocks.PeelNode.ofKept selection step
  · let selection := Classical.choose kept
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec kept)
    have nodeEq : node = MixedFixedRootComposition.Blocks.PeelNode.ofKept selection step :=
      Classical.choose_spec (Classical.choose_spec kept)
    clear_value step
    clear_value selection
    subst node
    exact ⟨current.afterKept R selection step next epsilon,
      CPSAt.afterKept_good R selection step next epsilon current originalIntegral Q reader good⟩
  · by_cases selectedO : ∃ (child : MoleculeData) (deletion : ODeletion R.data child)
        (shape : (generalCutOutputData R.data R.wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
            Finset.univ Finset.univ),
        node = ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩
    · let child := Classical.choose selectedO
      let deletion : ODeletion R.data child :=
        Classical.choose (Classical.choose_spec selectedO)
      have shape : (generalCutOutputData R.data R.wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
            Finset.univ Finset.univ :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec selectedO))
      have nodeEq : node = ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedO))
      clear_value deletion
      clear_value child
      subst node
      exact ⟨current.afterSelectedO R deletion shape next epsilon,
        CPSAt.afterSelectedO_good R deletion shape next epsilon current originalIntegral Q reader
          good originalSupport⟩
    · have selectedC : ∃ (site : R.data.incidence.Atom)
          (kind : R.data.incidence.atomKind site = .C)
          (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ),
          node = ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩ := by
        rcases nodeCases with candidate | candidate | candidate
        · exact False.elim (kept candidate)
        · exact False.elim (selectedO candidate)
        · exact candidate
      let site := Classical.choose selectedC
      have kind : R.data.incidence.atomKind site = .C :=
        Classical.choose (Classical.choose_spec selectedC)
      have shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
          false).incidence.PieceIsThree Finset.univ Finset.univ :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec selectedC))
      have nodeEq : node = ⟨Finset.univ.erase site,
          fun free next => .collisionSelect R.wf site kind shape free next⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedC))
      clear_value site
      subst node
      exact ⟨current.afterSelectedC R site kind shape next epsilon,
        CPSAt.afterSelectedC_good R site kind shape next epsilon current originalIntegral Q reader
          good originalSupport⟩

/-- The SAME actual prefix current with its original joint and measurable
certificate, chosen recursively through the actual build. Numerical
consumers use this value directly instead of choosing a new existential
witness at each index. -/
def actualPrefix
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon) :
    ∀ n, n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length ∨ n = 0 →
      {current : CPSAt d (actualBuildPrefixFreeRemainder output leaf no33B n)
          (actualBuildPrefixSpine output leaf no33B n)
        // current.Good p.epsilon
          (fun F => unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
            p.epsilon theta (fun obs => F obs.1 obs.2)) Q
          (actualBuildPrefixState output leaf no33B n d)}
  | 0, _ => by
      let current : CPSAt d (actualBuildPrefixFreeRemainder output leaf no33B 0)
          (actualBuildPrefixSpine output leaf no33B 0) :=
        ⟨choices, theta, fun F scalar state => F scalar state⟩
      refine ⟨current, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro scalar state
        rfl
      · intro H scalar state
        rfl
      · intro F
        rfl
      · intro F G dominated scalar state
        exact dominated scalar state
      · intro a finiteA F scalar state
        rfl
      · intro F hF
        exact hF
  | n + 1, bound => by
      have actualBound : n + 1 <
          (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
            (outputMolecule output.word leaf)).length := bound.resolve_right (by omega)
      let previous := actualPrefix output leaf no33B choices theta Q originalSupport
        n (Or.inl (by omega))
      let current := previous.1
      have good := previous.2
      let exposed := actual_build_prefix_head output leaf no33B n actualBound
      let node := Classical.choose exposed
      let remainder := Classical.choose_spec exposed
      let sameR := Classical.choose remainder
      have facts := Classical.choose_spec remainder
      have nodeCases := facts.1
      have spineEq := facts.2.1
      have readback := facts.2.2
      let R := actualBuildPrefixFreeRemainder output leaf no33B n
      let next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf :=
        Eq.mp (congrArg (fun R : MixedFixedRootComposition.Blocks.FreeRemainder
            (output.word.target leaf.1) => CoSpineOn R.data R.wf) sameR)
          (actualBuildPrefixSpine output leaf no33B (n + 1))
      let head := current.reindexSpine spineEq
      let originalIntegral := fun F : ℝ≥0∞ →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ =>
        unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
          theta (fun obs => F obs.1 obs.2)
      have headGood : head.Good p.epsilon originalIntegral Q
          (actualBuildPrefixState output leaf no33B n d) :=
        CPSAt.good_reindex spineEq current p.epsilon originalIntegral Q _ good
      have prefixSupport : ∀ original, Q original ≠ 0 → ∀ atom,
          actualBuildPrefixState output leaf no33B n d original ∈
            (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon := by
        intro original nonzero
        exact actual_prefix_regular p output leaf no33B original (originalSupport original nonzero)
          n (by omega)
      let after := CPSAt.afterActualNode R node next p.epsilon head originalIntegral Q
        (actualBuildPrefixState output leaf no33B n d) headGood nodeCases prefixSupport
      refine ⟨after.1.undoRemainderCast sameR
        (actualBuildPrefixSpine output leaf no33B (n + 1)), ?_⟩
      exact CPSAt.good_undoRemainderCast sameR
        (actualBuildPrefixSpine output leaf no33B (n + 1)) after.1 p.epsilon originalIntegral Q
        (actualBuildPrefixState output leaf no33B (n + 1) d) _ (readback d) after.2


private theorem exists_actual_prefix_lift
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon) :
    ∀ n, n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length ∨ n = 0 →
      ∃ current : CPSAt d (actualBuildPrefixFreeRemainder output leaf no33B n)
          (actualBuildPrefixSpine output leaf no33B n),
        current.Good p.epsilon
          (fun F => unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
            p.epsilon theta (fun obs => F obs.1 obs.2)) Q
          (actualBuildPrefixState output leaf no33B n d) := by
  intro n bound
  let packet := actualPrefix p output leaf no33B choices theta Q originalSupport n bound
  exact ⟨packet.1, packet.2⟩

/-- Specialize the SAME actual prefix current to the literal Covered
weighted source. Its original regular support is supplied by that source;
the caller does not choose a new continuation or a support certificate. -/
def coveredWeightedActualPrefix
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    {current : CPSAt d (actualBuildPrefixFreeRemainder output leaf no33B n)
      (actualBuildPrefixSpine output leaf no33B n) //
      current.Good p.epsilon
        (fun F => unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
          p.epsilon theta (fun obs => F obs.1 obs.2))
        (coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
          orientations schedule theta beta) (actualBuildPrefixState output leaf no33B n d)} :=
  actualPrefix p output leaf no33B choices theta
    (coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta)
    (fun original nonzero => covered_weighted_graph_restored_nonzero_regular p hd two f0
      finite output leaf no33B choices orientations schedule theta beta q ell before highest
        original nonzero) n bound

/-- The SAME actual word's complete correlated state is read inside its
actual prefix continuation. The complete lift is constructed by the real
kept kernels and selected flux/restorations; no other kernel is selected.
The joint assertion is restricted to the literal original support/cell and
fixed-theta graph of the Covered PLUS source. -/
theorem exists_covered_actual_prefix_joint_lift
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let S := actualBuildPrefixSpine output leaf no33B n
    let Q := coveredGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta
    ∃ (tailChoices : Choices S.2) (tailTheta : Angles S.2 d)
      (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞) →
        ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
      (∀ F, unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
          p.epsilon theta (fun obs => F obs.1 obs.2) =
        unweighted S.2 tailChoices R.full d p.epsilon tailTheta
          (fun obs => lift F obs.1 obs.2)) ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        ∀ scalar state,
          lift (fun b original => Q original *
              H b (actualBuildPrefixState output leaf no33B n d original) original) scalar state =
            lift (fun b original => Q original * H b state original) scalar state) ∧
      (∀ scalar state, lift (fun _ _ => 0) scalar state = 0) ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞,
        ∀ scalar state, lift (fun b original => Q original * H b original) scalar state ≠ 0 →
        ∀ atom, state ∈
          (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
      (∀ F G, (∀ b original, F b original ≤ G b original) →
        ∀ scalar state, lift F scalar state ≤ lift G scalar state) ∧
      (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar state,
        lift (fun b original => a * F b original) scalar state = a * lift F scalar state) ∧
      (∀ F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞,
        Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (output.word.target leaf.1).incidence => F obs.1 obs.2) →
          Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            R.data.incidence => lift F obs.1 obs.2)) := by
  let Q := coveredGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
    schedule theta
  have originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon := by
    intro original nonzero
    exact covered_graph_restored_nonzero_regular p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest original nonzero
  obtain ⟨current, good⟩ := exists_actual_prefix_lift p output leaf no33B choices theta Q
    originalSupport n bound
  refine ⟨current.choices, current.theta, current.lift, good.factor, good.joint, good.zero, ?_, good.mono, good.finite_mul,
    good.joint_measurable⟩
  intro H scalar state nonzero
  exact current.support good.zero Q (actualBuildPrefixState output leaf no33B n d) good.joint
    (fun state => ∀ atom, state ∈
      (canonicalFamily (actualBuildPrefixFreeRemainder output leaf no33B n).wf atom).definition73RegularContactStateSet
        p.epsilon)
    (fun original sourceNonzero => by
      rcases bound with stepBound | zeroPrefix
      · exact actual_prefix_regular p output leaf no33B original
          (originalSupport original sourceNonzero) n stepBound
      · subst n
        rw [(actual_build_prefix_zero output leaf no33B).2 d original]
        exact originalSupport original sourceNonzero) H scalar state nonzero

/-- The original unweighted integral itself now consumes the actual prefix
reader, while the SAME original state remains inside the lifted observable.
This is the canonical joint transport needed before the primitive estimate
(9.78), not an estimate or the full (9.75)/(9.81) rate. -/
theorem covered_unweighted_actual_prefix_joint_integral
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let S := actualBuildPrefixSpine output leaf no33B n
    let Q := coveredGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta
    ∃ (tailChoices : Choices S.2) (tailTheta : Angles S.2 d)
      (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞) →
        ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
      ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
          theta (fun obs => Q obs.2 *
            H obs.1 (actualBuildPrefixState output leaf no33B n d obs.2) obs.2) =
          unweighted S.2 tailChoices R.full d p.epsilon tailTheta
            (fun obs => lift (fun b original => Q original * H b obs.2 original) obs.1 obs.2) := by
  obtain ⟨tailChoices, tailTheta, lift, factor, joint, _zero, _support, _mono, _finiteMul, _measurable⟩ :=
    exists_covered_actual_prefix_joint_lift p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n bound
  refine ⟨tailChoices, tailTheta, lift, ?_⟩
  intro H
  refine (factor (fun b original =>
    coveredGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta original * H b (actualBuildPrefixState output leaf no33B n d original)
        original)).trans ?_
  apply congrArg (unweighted (actualBuildPrefixSpine output leaf no33B n).2 tailChoices
    (actualBuildPrefixFreeRemainder output leaf no33B n).full d p.epsilon tailTheta)
  funext obs
  exact joint H obs.1 obs.2
/-- The SAME weighted actual word's complete correlated state is read inside its
actual prefix continuation. The complete lift is constructed by the real
kept kernels and selected flux/restorations; no other kernel is selected.
The joint assertion is restricted to the literal original support/cell and
fixed-theta graph of the Covered PLUS source. -/
theorem exists_covered_weighted_actual_prefix_joint_lift
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let S := actualBuildPrefixSpine output leaf no33B n
    let Q := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta beta
    ∃ (tailChoices : Choices S.2) (tailTheta : Angles S.2 d)
      (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞) →
        ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
      (∀ F, unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
          p.epsilon theta (fun obs => F obs.1 obs.2) =
        unweighted S.2 tailChoices R.full d p.epsilon tailTheta
          (fun obs => lift F obs.1 obs.2)) ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        ∀ scalar state,
          lift (fun b original => Q original *
              H b (actualBuildPrefixState output leaf no33B n d original) original) scalar state =
            lift (fun b original => Q original * H b state original) scalar state) ∧
      (∀ scalar state, lift (fun _ _ => 0) scalar state = 0) ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞,
        ∀ scalar state, lift (fun b original => Q original * H b original) scalar state ≠ 0 →
        ∀ atom, state ∈
          (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
      (∀ F G, (∀ b original, F b original ≤ G b original) →
        ∀ scalar state, lift F scalar state ≤ lift G scalar state) ∧
      (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar state,
        lift (fun b original => a * F b original) scalar state = a * lift F scalar state) ∧
      (∀ F : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞,
        Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (output.word.target leaf.1).incidence => F obs.1 obs.2) →
          Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            R.data.incidence => lift F obs.1 obs.2)) := by
  let Q := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
    schedule theta beta
  let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta q ell before highest n bound
  let current := packet.1
  have good := packet.2
  refine ⟨current.choices, current.theta, current.lift, good.factor, good.joint, good.zero, ?_, good.mono, good.finite_mul,
    good.joint_measurable⟩
  intro H scalar state nonzero
  exact current.support good.zero Q (actualBuildPrefixState output leaf no33B n d) good.joint
    (fun state => ∀ atom, state ∈
      (canonicalFamily (actualBuildPrefixFreeRemainder output leaf no33B n).wf atom).definition73RegularContactStateSet
        p.epsilon)
    (fun original sourceNonzero => by
      rcases bound with stepBound | zeroPrefix
      · exact actual_prefix_regular p output leaf no33B original
          (covered_weighted_graph_restored_nonzero_regular p hd two f0 finite output leaf
            no33B choices orientations schedule theta beta q ell before highest original sourceNonzero)
          n stepBound
      · subst n
        rw [(actual_build_prefix_zero output leaf no33B).2 d original]
        exact covered_weighted_graph_restored_nonzero_regular p hd two f0 finite output leaf
          no33B choices orientations schedule theta beta q ell before highest original sourceNonzero)
    H scalar state nonzero

/-- The original weighted unweighted integral itself now consumes the actual prefix
reader, while the SAME original state remains inside the lifted observable.
This is the canonical joint transport needed before the primitive estimate
(9.78), not an estimate or the full (9.75)/(9.81) rate. -/
theorem covered_weighted_unweighted_actual_prefix_joint_integral
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let S := actualBuildPrefixSpine output leaf no33B n
    let Q := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta beta
    ∃ (tailChoices : Choices S.2) (tailTheta : Angles S.2 d)
      (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞) →
        ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
      ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
          theta (fun obs => Q obs.2 *
            H obs.1 (actualBuildPrefixState output leaf no33B n d obs.2) obs.2) =
          unweighted S.2 tailChoices R.full d p.epsilon tailTheta
            (fun obs => lift (fun b original => Q original * H b obs.2 original) obs.1 obs.2) := by
  obtain ⟨tailChoices, tailTheta, lift, factor, joint, _zero, _support, _mono, _finiteMul, _measurable⟩ :=
    exists_covered_weighted_actual_prefix_joint_lift p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n bound
  refine ⟨tailChoices, tailTheta, lift, ?_⟩
  intro H
  refine (factor (fun b original =>
    coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta beta original * H b (actualBuildPrefixState output leaf no33B n d original)
        original)).trans ?_
  apply congrArg (unweighted (actualBuildPrefixSpine output leaf no33B n).2 tailChoices
    (actualBuildPrefixFreeRemainder output leaf no33B n).full d p.epsilon tailTheta)
  funext obs
  exact joint H obs.1 obs.2


/-- The actual second (9.75) Gaussian payment, with its original leaf cell,
parameter graph, sector, velocity cap and original payload nonzero mask.
The selected flux is not divided out or paid again. -/
def coveredSpeedGaussianGraphOriginalTest
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (allEdgeCell output leaf).indicator fun original =>
    Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest p hd two f0 finite
      output leaf no33B choices orientations theta beta Bq alpha Cv (0, original)

/-- This Gaussian payment uses exactly the original deletion restoration,
not a separately chosen source reader or native kernel. -/
def coveredSpeedGaussianGraphRestoredTest
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    (coveredSpeedGaussianGraphOriginalTest p hd two f0 finite output leaf no33B choices
      orientations theta beta Bq alpha Cv)

private theorem measurable_speed_gaussian_original_test
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredSpeedGaussianGraphOriginalTest p hd two f0 finite output leaf no33B
      choices orientations theta beta Bq alpha Cv) := by
  have paid := (Section92ActualCoveredWordSpeedGaussian.measurable_sector_tests
    p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv
      q ell before highest).2
  exact (paid.comp (measurable_const.prodMk measurable_id)).indicator
    (measurableSet_allEdgeCell output leaf)

/-- THIS restored Gaussian source controls the actual build prefix with
the unchanged beta/10 coefficient. The original contact/cell masks supply
the readback; no arbitrary restored support or finite CPS is assumed. -/
theorem covered_speed_gaussian_actual_prefix_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ) (guard : n = 0 ∨ n <
      (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n d state
    let original := ActualODeletionContactReconstruction.prefixContactExpansion
      (output.word.trace leaf.1) input.presentations p.epsilon state
    coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
        orientations schedule theta beta Bq alpha Cv state ≤
      (ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ sourceSelectedAtoms output leaf no33B,
          (1 + ‖((input.presentations atom).incomingPhasePair original.1).1.2 -
            ((input.presentations atom).incomingPhasePair original.1).2.2‖)) := by
  intro R read original
  have paidMeas := measurable_speed_gaussian_original_test p hd two f0 finite output leaf
    no33B choices orientations theta beta Bq alpha Cv q ell before highest
  unfold coveredSpeedGaussianGraphRestoredTest
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
  by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations p.epsilon
  · rw [Set.indicator_of_mem support]
    unfold coveredSpeedGaussianGraphOriginalTest
    by_cases cell : original ∈ allEdgeCell output leaf
    · change (allEdgeCell output leaf).indicator _ original ≤ _
      rw [Set.indicator_of_mem cell]
      have bound := Section92ActualCoveredWordSpeedGaussian.actual_sector_gaussian_prefix_bound
        p hd two f0 finite output leaf no33B choices orientations theta beta Bq nonnegative
          alpha Cv n guard (0, original)
      have recover := ActualODeletionContactReconstruction.stateTransport_prefixContactExpansion
        (output.word.trace leaf.1) input.presentations p.epsilon state
      dsimp only [original] at bound
      rw [recover] at bound
      exact bound
    · change (allEdgeCell output leaf).indicator _ original ≤ _
      rw [Set.indicator_of_notMem cell]
      exact bot_le
  · rw [Set.indicator_of_notMem support]
    exact bot_le

private theorem speed_gaussian_original_zero_of_weighted_zero
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (zeroQ : coveredWeightedGraphOriginalTest p hd two f0 finite output leaf no33B
      choices orientations theta beta original = 0) :
    coveredSpeedGaussianGraphOriginalTest p hd two f0 finite output leaf no33B
      choices orientations theta beta Bq alpha Cv original = 0 := by
  by_cases cell : original ∈ allEdgeCell output leaf
  · unfold coveredSpeedGaussianGraphOriginalTest
    rw [Set.indicator_of_mem cell]
    unfold Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
    split_ifs with paid
    · have payloadZero : Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
          p hd two f0 finite input beta original = 0 := by
        simpa only [coveredWeightedGraphOriginalTest, Set.indicator_of_mem cell,
          ite_eq_left paid.1] using zeroQ
      exact False.elim (paid.2.2 payloadZero)
    · rfl
  · exact Set.indicator_of_notMem cell _

private theorem weighted_restored_test_ne_top
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta beta state ≠ ⊤ := by
  have amplitude := Section92ActualCoveredRestoredWordGaussian.restored_coveredWeightedPlusPayload_le_gaussian
    p hd two f0 finite input tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound output leaf no33B choices orientations theta schedule state
  change coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
    schedule theta beta state ≤ _ at amplitude
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)) amplitude

private theorem speed_gaussian_restored_zero_of_weighted_zero
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (zeroQ : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta state = 0) :
    coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta beta Bq alpha Cv state = 0 := by
  have originalMeas := measurable_weighted_original_graph_test p hd two f0 finite output leaf
    no33B choices orientations theta beta q ell before highest
  have paidMeas := measurable_speed_gaussian_original_test p hd two f0 finite output leaf
    no33B choices orientations theta beta Bq alpha Cv q ell before highest
  unfold coveredWeightedGraphRestoredTest at zeroQ
  unfold coveredSpeedGaussianGraphRestoredTest
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ originalMeas]
    at zeroQ
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
  by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations p.epsilon
  · rw [Set.indicator_of_mem support] at zeroQ ⊢
    exact speed_gaussian_original_zero_of_weighted_zero p hd two f0 finite output leaf no33B
      choices orientations theta beta Bq alpha Cv _ zeroQ
  · exact Set.indicator_of_notMem support _

-- This algebra transfers the already constructed original-Q joint property.
-- Q=0 uses the actual zero mask; otherwise Q is genuinely finite. G may be
-- infinite. No incoming flux or primitive mass is divided by this identity.
private theorem same_lift_supported_joint {Original Current : Type*}
    (Q G : Original → ℝ≥0∞) (finiteQ : ∀ original, Q original ≠ ⊤)
    (supported : ∀ original, Q original = 0 → G original = 0)
    (reader : Original → Current)
    (lift : (ℝ≥0∞ → Original → ℝ≥0∞) → ℝ≥0∞ → Current → ℝ≥0∞)
    (joint : ∀ H : ℝ≥0∞ → Current → Original → ℝ≥0∞,
      ∀ scalar current,
        lift (fun b original => Q original * H b (reader original) original) scalar current =
        lift (fun b original => Q original * H b current original) scalar current) :
    ∀ H : ℝ≥0∞ → Current → Original → ℝ≥0∞, ∀ scalar current,
      lift (fun b original => G original * H b (reader original) original) scalar current =
      lift (fun b original => G original * H b current original) scalar current := by
  have cancel (original : Original) : Q original * (G original / Q original) = G original :=
    ENNReal.mul_div_cancel' (supported original)
      (fun infinite => False.elim (finiteQ original infinite))
  intro H scalar current
  have replace := joint (fun b state original =>
    (G original / Q original) * H b state original) scalar current
  simpa only [← mul_assoc, cancel] using replace


/-- The Gaussian payment inherits joint readback on the SUPPLIED original-Q
lift. Original-Q pointwise finiteness is produced from the true strict-earlier
Covered bound; the payment's zero support is produced from its literal masks.
There is no new factory and no assumption of finite CPS or integral rate. -/
theorem covered_speed_gaussian_same_lift_joint
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞) →
      ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence → ℝ≥0∞)
    (originalJoint : ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence →
        Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        lift (fun b original =>
          coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
            orientations schedule theta beta original *
              H b (actualBuildPrefixState output leaf no33B n d original) original) scalar state =
          lift (fun b original =>
            coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
              orientations schedule theta beta original * H b state original) scalar state) :
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    Measurable G ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        ∀ scalar state,
          lift (fun b original => G original *
              H b (actualBuildPrefixState output leaf no33B n d original) original) scalar state =
            lift (fun b original => G original * H b state original) scalar state) := by
  constructor
  · exact measurable_restoredObservable _ schedule input.presentations p.epsilon
      (measurable_speed_gaussian_original_test p hd two f0 finite output leaf no33B choices
        orientations theta beta Bq alpha Cv q ell before highest)
  · exact same_lift_supported_joint
      (coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
        schedule theta beta)
      (coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
        schedule theta beta Bq alpha Cv)
      (weighted_restored_test_ne_top p hd two f0 finite output leaf no33B choices orientations
        schedule theta tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative
          solutionBound)
      (speed_gaussian_restored_zero_of_weighted_zero p hd two f0 finite output leaf no33B choices
        orientations schedule theta beta Bq alpha Cv q ell before highest)
      (actualBuildPrefixState output leaf no33B n d) lift originalJoint

/-- The literal Gaussian second-(9.75) wordPairing consumes this SAME actual
prefix lift. Its complete original state remains correlated inside the
lifted test; its scalar slot is ignored literally, not paid a second time.
The equality and measurability do not assert finite primitive mass. -/
theorem covered_speed_gaussian_actual_prefix_integral
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let S := actualBuildPrefixSpine output leaf no33B n
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    ∃ (tailChoices : Choices S.2) (tailTheta : Angles S.2 d)
      (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (output.word.target leaf.1).incidence → ℝ≥0∞) →
        ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
      Measurable G ∧
      wordPairing output leaf no33B choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest p hd two f0 finite
            output leaf no33B choices orientations theta beta Bq alpha Cv) =
        unweighted S.2 tailChoices R.full d p.epsilon tailTheta
          (fun obs => lift (fun _ original => G original) obs.1 obs.2) ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
            theta (fun obs => G obs.2 *
              H obs.1 (actualBuildPrefixState output leaf no33B n d obs.2) obs.2) =
          unweighted S.2 tailChoices R.full d p.epsilon tailTheta
            (fun obs => lift (fun b original => G original * H b obs.2 original) obs.1 obs.2)) := by
  obtain ⟨tailChoices, tailTheta, lift, factor, originalJoint, _zero, _support, _mono,
    _finiteMul, _measurable⟩ := exists_covered_weighted_actual_prefix_joint_lift
      p hd two f0 finite output leaf no33B choices orientations schedule theta beta q ell
        before highest n bound
  have paid := covered_speed_gaussian_same_lift_joint p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv n lift originalJoint
  let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta Bq alpha Cv
  refine ⟨tailChoices, tailTheta, lift, paid.1, ?_, ?_⟩
  · have sameScalar (scalar : ℝ≥0∞) :
        (allEdgeCell output leaf).indicator (fun original =>
          Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest p hd two f0 finite
            output leaf no33B choices orientations theta beta Bq alpha Cv (scalar, original)) =
          coveredSpeedGaussianGraphOriginalTest p hd two f0 finite output leaf no33B choices
            orientations theta beta Bq alpha Cv := rfl
    change unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
      p.epsilon theta (fun obs => restoredObservable (output.word.trace leaf.1) schedule
        input.presentations p.epsilon _ obs.2) = _
    simp only [sameScalar]
    exact factor (fun _ original => G original)
  · intro H
    refine (factor (fun b original => G original *
      H b (actualBuildPrefixState output leaf no33B n d original) original)).trans ?_
    apply congrArg (unweighted (actualBuildPrefixSpine output leaf no33B n).2 tailChoices
      (actualBuildPrefixFreeRemainder output leaf no33B n).full d p.epsilon tailTheta)
    funext obs
    exact paid.2 H obs.1 obs.2


/-- Exact reweighting data consumed by the SAME canonical native primitive.
The quotient is of the finite original density Q, never incoming flux;
its support and sector are produced by the literal Gaussian payment mask. -/
theorem covered_speed_gaussian_reweight_data
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let Q := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    Measurable Q ∧ Measurable G ∧ (∀ state, Q state * (G state / Q state) = G state) ∧
      (∀ state, G state ≠ 0 →
        let original := ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
          input.presentations p.epsilon state
        original ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∧
          ∀ edge, ‖(original.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) := by
  have originalMeas := measurable_weighted_original_graph_test p hd two f0 finite output leaf
    no33B choices orientations theta beta q ell before highest
  have paidMeas := measurable_speed_gaussian_original_test p hd two f0 finite output leaf
    no33B choices orientations theta beta Bq alpha Cv q ell before highest
  refine ⟨measurable_restoredObservable _ schedule input.presentations p.epsilon originalMeas,
    measurable_restoredObservable _ schedule input.presentations p.epsilon paidMeas, ?_, ?_⟩
  · intro state
    exact ENNReal.mul_div_cancel'
      (speed_gaussian_restored_zero_of_weighted_zero p hd two f0 finite output leaf no33B choices
        orientations schedule theta beta Bq alpha Cv q ell before highest state)
      (fun infinite => False.elim (weighted_restored_test_ne_top p hd two f0 finite output leaf
        no33B choices orientations schedule theta tau_same beta betaPositive q ell before highest
          T horizon Bq BqNonnegative solutionBound state infinite))
  · intro state nonzero
    unfold coveredSpeedGaussianGraphRestoredTest at nonzero
    rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
      at nonzero
    by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
        input.presentations p.epsilon
    · rw [Set.indicator_of_mem support] at nonzero
      unfold coveredSpeedGaussianGraphOriginalTest at nonzero
      by_cases cell : ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1) input.presentations
          p.epsilon state ∈ allEdgeCell output leaf
      · rw [Set.indicator_of_mem cell] at nonzero
        unfold Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest at nonzero
        split_ifs at nonzero with paid
        · exact paid.2.1
        · exact False.elim (nonzero rfl)
      · exact False.elim (nonzero (Set.indicator_of_notMem cell _))
    · exact False.elim (nonzero (Set.indicator_of_notMem support _))

private theorem covered_weighted_payload_zero_outside_time
    (beta : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (outside : original.2 ∉ definition73RealAssociatedTimeDomain
      source.molecule.data.layers input.tau) :
    Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
      p hd two f0 finite input beta original = 0 := by
  have qZero : coveredPlusQ p hd two f0 finite input original = 0 := by
    unfold coveredPlusQ
    rw [ite_eq_right outside, mul_zero]
  have payloadZero : coveredPlusPayload p hd two f0 finite input original = 0 := by
    unfold coveredPlusPayload
    by_cases member : original ∈
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support
    · rw [Set.indicator_of_mem member, qZero, ENNReal.ofReal_zero]
    · exact Set.indicator_of_notMem member _
  unfold Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
  rw [payloadZero, zero_mul]

/-- The actual9.75 leaf pairing is zero outside its COMPLETE original
projected clock domain. The sourceSelectedAtoms product is exactly the one
in the published same-choice wordReorder statement; no additional scalar
flux is multiplied. This preserves all clock correlations, including the
empty-selected/full-omitted case, before commonB is paid at fixed Delta. -/
theorem covered_weighted_original_flux_J_zero_outside_projected_clocks
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (omega : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ)
    (velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d)
    (beta : ℝ)
    (outside : wordSelectedClocks output leaf no33B time ∉
      ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)) :
    let theta := (terminalCoordinates (wordSpine output leaf no33B).2 d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    wordPairing output leaf no33B choices schedule input.presentations theta
      (fun obs => (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
            wordReadbackGraph output leaf no33B choices orientations input.presentations then
          Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
            p hd two f0 finite input beta obs.2 else 0) = 0 := by
  intro theta
  have testZero : (fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      (∏ atom ∈ sourceSelectedAtoms output leaf no33B,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
      if (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
          p hd two f0 finite input beta obs.2 else 0) = fun _ => 0 := by
    funext obs
    by_cases graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, obs.2) ∈
        wordReadbackGraph output leaf no33B choices orientations input.presentations
    · rw [ite_eq_left graph]
      have outsideTime : obs.2.2 ∉ definition73RealAssociatedTimeDomain
          source.molecule.data.layers input.tau := by
        intro intime
        exact outside (wordSelectedClocks_mem_projectedDomain_of_graph output leaf
          no33B choices orientations input.presentations omega time velocity obs.2 graph
          input.tau intime)
      rw [covered_weighted_payload_zero_outside_time p hd two f0 finite beta obs.2 outsideTime,
        mul_zero]
    · rw [ite_eq_right graph, mul_zero]
  rw [testZero]
  have zeroPair := wordPairing_const_mul output leaf no33B choices schedule
    input.presentations theta (0 : ℝ≥0∞) (by simp)
    (W := fun _ => 1) measurable_const
  simpa only [zero_mul] using zeroPair


/-- The SAME Gaussian second-(9.75) pairing is zero outside all original
projected clocks. Its original-payload nonzero mask supplies this support;
no selected flux is cancelled, and the empty-selected/full-omitted case
retains the literal original domain before the common clock payment. -/
theorem covered_speed_gaussian_J_zero_outside_projected_clocks
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (omega : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ)
    (velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (outside : wordSelectedClocks output leaf no33B time ∉
      ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)) :
    let theta := (terminalCoordinates (wordSpine output leaf no33B).2 d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    wordPairing output leaf no33B choices schedule input.presentations theta
      (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest p hd two f0 finite
        output leaf no33B choices orientations theta beta Bq alpha Cv) = 0 := by
  intro theta
  have testZero : Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
      p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv =
        fun _ => 0 := by
    funext obs
    unfold Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
    split_ifs with paid
    · have outsideTime : obs.2.2 ∉ definition73RealAssociatedTimeDomain
          source.molecule.data.layers input.tau := by
        intro intime
        exact outside (wordSelectedClocks_mem_projectedDomain_of_graph output leaf
          no33B choices orientations input.presentations omega time velocity obs.2 paid.1
            input.tau intime)
      exact False.elim (paid.2.2 (covered_weighted_payload_zero_outside_time
        p hd two f0 finite beta obs.2 outsideTime))
    · rfl
  rw [testZero]
  have zeroPair := wordPairing_const_mul output leaf no33B choices schedule
    input.presentations theta (0 : ℝ≥0∞) (by simp) (W := fun _ => 1) measurable_const
  simpa only [zero_mul] using zeroPair

private def selected_word_clock_index_equiv
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
      (Finset.univ \ sourceSelectedAtoms output leaf no33B)) ≃
      ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) :=
  let doubleComplement :
      ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)) ≃
        ↥(sourceSelectedAtoms output leaf no33B) :=
    { toFun := fun atom => ⟨atom.val, by
        by_contra absent
        exact (Finset.mem_sdiff.mp atom.property).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)⟩
      invFun := fun atom => ⟨atom.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        intro omitted
        exact (Finset.mem_sdiff.mp omitted).2 atom.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  (doubleComplement.trans (sourceSelectedEquiv output leaf no33B).symm).trans
    (selectedAtomTerminalEquiv (wordSpine output leaf no33B).2)

/-- The literal selected clocks preserve product Lebesgue measure. This
is just the actual retained-atom/terminal bijection, including an empty
selected set; no independent clock domains are introduced. -/
theorem measurePreserving_wordSelectedClocks
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    MeasurePreserving (wordSelectedClocks output leaf no33B) volume volume := by
  let e := selected_word_clock_index_equiv p output leaf no33B
  have same : wordSelectedClocks output leaf no33B =
      MeasurableEquiv.piCongrLeft (fun _ :
        ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
          (Finset.univ \ sourceSelectedAtoms output leaf no33B)) => ℝ) e.symm := by
    funext time atom
    change time (e atom) = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm) time atom
    have reindex := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm time (e atom)
    simpa only [Equiv.symm_apply_apply] using reindex.symm
  rw [same]
  exact volume_measurePreserving_piCongrLeft _ e.symm

/-- The SAME complete projected-clock domain has the same volume under
the actual terminal-named clocks used by9.75. All omitted coordinates,
including the full-omitted zero-dimensional case, remain in this domain. -/
theorem volume_wordSelectedClocks_projected_domain
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    volume {time | wordSelectedClocks output leaf no33B time ∈
      ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)} =
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)) := by
  exact (measurePreserving_wordSelectedClocks p output leaf no33B).measure_preimage
    (ActualProjectedClockDomain.measurableSet_projectedDomain
      source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B)).nullMeasurableSet

/-- The literal restored source keeps the entire unpaid inventory of the
SAME actual prefix.  Its trace/selected inventory is produced by the source
bound; the restoration, contact and leaf cell are unchanged. -/
theorem covered_speed_gaussian_actual_prefix_unpaid_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ) (guard : n = 0 ∨ n <
      (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let S := actualBuildPrefixSpine output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n d state
    let original := ActualODeletionContactReconstruction.prefixContactExpansion
      (output.word.trace leaf.1) input.presentations p.epsilon state
    coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
        orientations schedule theta beta Bq alpha Cv state ≤
      (ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selectedAtoms S.2,
          (1 + ‖((canonicalFamily R.wf atom).incomingPhasePair read.1).1.2 -
            ((canonicalFamily R.wf atom).incomingPhasePair read.1).2.2‖)) := by
  intro R S read original
  have paidMeas := measurable_speed_gaussian_original_test p hd two f0 finite output leaf
    no33B choices orientations theta beta Bq alpha Cv q ell before highest
  unfold coveredSpeedGaussianGraphRestoredTest
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
  by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations p.epsilon
  · rw [Set.indicator_of_mem support]
    unfold coveredSpeedGaussianGraphOriginalTest
    by_cases cell : original ∈ allEdgeCell output leaf
    · change (allEdgeCell output leaf).indicator _ original ≤ _
      rw [Set.indicator_of_mem cell]
      have bound := Section92ActualCoveredWordSpeedGaussian.actual_sector_gaussian_prefix_unpaid_bound
        p hd two f0 finite output leaf no33B choices orientations theta beta Bq nonnegative
          alpha Cv n guard (0, original)
      have recover := ActualODeletionContactReconstruction.stateTransport_prefixContactExpansion
        (output.word.trace leaf.1) input.presentations p.epsilon state
      dsimp only [original] at bound
      rw [recover] at bound
      exact bound
    · change (allEdgeCell output leaf).indicator _ original ≤ _
      rw [Set.indicator_of_notMem cell]
      exact bot_le
  · rw [Set.indicator_of_notMem support]
    exact bot_le

/-- Choose original edges before reading states, through the SAME deletion
trace and literal prefix STAR reader. No injectivity or phase law is
inferred merely from this choice. -/
def actualPrefixSourceEdge
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (edge : (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence.Edge) :
    source.molecule.data.incidence.Edge :=
  Classical.choose ((output.word.trace leaf.1).edgeMap_surjective
    (actualBuildPrefixOriginalEdge output leaf no33B n edge))

private theorem actual_prefix_original_gaussian_velocity_cap
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    ∀ edge, ‖((actualBuildPrefixState output leaf no33B n d state).1 edge).2‖ ≤
      |Real.log p.epsilon| ^ Cv := by
  let trace := output.word.trace leaf.1
  let original := ActualODeletionContactReconstruction.prefixContactExpansion trace
    input.presentations p.epsilon state
  have nonzeroQ : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta state ≠ 0 := by
    intro zeroQ
    exact nonzero (speed_gaussian_restored_zero_of_weighted_zero p hd two f0 finite output leaf
      no33B choices orientations schedule theta beta Bq alpha Cv q ell before highest state zeroQ)
  have qualified := Section92ActualCoveredRestoredWordGaussian.restored_coveredWeightedPlusPayload_nonzero_readback
    p hd two f0 finite input beta q ell before highest output leaf no33B choices orientations
      theta schedule state nonzeroQ
  have originalRegular : ∀ atom, original ∈
      (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
    intro atom
    simpa only [MeasurableEquiv.apply_symm_apply] using qualified.1.1.2 atom
  have originalCaps := (covered_speed_gaussian_reweight_data p hd two f0 finite output leaf
    no33B choices orientations schedule theta tau_same beta betaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv).2.2.2 state nonzero
  intro edge
  let originalEdge := actualPrefixSourceEdge p output leaf no33B n edge
  have mapped : trace.edgeMap originalEdge = actualBuildPrefixOriginalEdge output leaf no33B n edge :=
    Classical.choose_spec (trace.edgeMap_surjective
      (actualBuildPrefixOriginalEdge output leaf no33B n edge))
  have phase := stateTransport_phase_edgeMap_of_regular trace input.presentations p.epsilon
    original originalRegular originalEdge
  rw [mapped, qualified.2.2] at phase
  rw [actual_build_prefix_all_edge_phase_readback output leaf no33B n d state edge, phase]
  exact originalCaps.2 originalEdge

/-- The same actual Gaussian continuation retains the original ALLedge
velocity cap, through its own joint and zero laws. No ambient null set is
restricted to a copied-root fiber and no cap indicator changes the test. -/
theorem covered_speed_gaussian_actual_prefix_velocity_cap
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state, packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      ∀ edge, ‖(state.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
  intro packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_joint p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  exact packet.1.support packet.2.zero G (actualBuildPrefixState output leaf no33B n d) joint
    (fun current => ∀ edge, ‖(current.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv)
    (fun original sourceNonzero => actual_prefix_original_gaussian_velocity_cap p hd two f0 finite
      output leaf no33B choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n original sourceNonzero)
    H scalar state nonzero

private theorem actual_prefix_original_gaussian_position_box
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    actualBuildPrefixState output leaf no33B n d state ∈
      ActualFreeSpatialBoxDescent.edgePositionBox
        (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence
        (fun edge => latticePosition (alpha
          (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
            (source.molecule.data.incidence.lineOfEdge (actualPrefixSourceEdge p output leaf no33B n edge)))))
        (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
          source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
            (source.molecule.data.incidence.lineOfEdge (actualPrefixSourceEdge p output leaf no33B n edge))) := by
  let trace := output.word.trace leaf.1
  let original := ActualODeletionContactReconstruction.prefixContactExpansion trace
    input.presentations p.epsilon state
  have nonzeroQ : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta state ≠ 0 := by
    intro zeroQ
    exact nonzero (speed_gaussian_restored_zero_of_weighted_zero p hd two f0 finite output leaf
      no33B choices orientations schedule theta beta Bq alpha Cv q ell before highest state zeroQ)
  have qualified := Section92ActualCoveredRestoredWordGaussian.restored_coveredWeightedPlusPayload_nonzero_readback
    p hd two f0 finite input beta q ell before highest output leaf no33B choices orientations
      theta schedule state nonzeroQ
  have regular : ∀ atom, original ∈
      (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
    intro atom
    simpa only [MeasurableEquiv.apply_symm_apply] using qualified.1.1.2 atom
  have domain : original.2 ∈ definition73RealAssociatedTimeDomain
      source.molecule.data.layers input.tau := by
    by_contra outside
    apply qualified.1.1.1
    unfold QualifiedSourceInput.originalPlusQ
    have outsideInput :
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
          original).2 ∉ definition73RealAssociatedTimeDomain
            source.molecule.data.layers input.tau := outside
    rw [ite_eq_right outsideInput, mul_zero]
  have sector := (covered_speed_gaussian_reweight_data p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv).2.2.2 state nonzero
  let representative : (output.word.target leaf.1).incidence.Edge →
      source.molecule.data.incidence.Edge :=
    fun edge => Classical.choose (trace.edgeMap_surjective edge)
  let center : source.molecule.data.incidence.Edge → Position d := fun edge =>
    latticePosition (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge edge)))
  let radius : source.molecule.data.incidence.Edge → ℝ := fun edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge edge)
  have targetBox : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      (output.word.target leaf.1).incidence (center ∘ representative) (radius ∘ representative) := by
    intro edge
    have mapped : trace.edgeMap (representative edge) = edge :=
      Classical.choose_spec (trace.edgeMap_surjective edge)
    have phase := stateTransport_phase_edgeMap_of_regular trace input.presentations
      p.epsilon original regular (representative edge)
    rw [mapped, qualified.2.2] at phase
    change ‖(state.1 edge).1 - center (representative edge)‖ ≤ radius (representative edge)
    rw [phase]
    exact Section92ActualCoveredOriginalPlusSpatialBox.original_plus_sector_all_edge_box
      input alpha original regular sector.1 domain (|Real.log p.epsilon| ^ Cv)
        (Real.rpow_nonneg (abs_nonneg _) _) sector.2 (representative edge)
  exact actual_build_prefix_position_box output leaf no33B n d
    (center ∘ representative) (radius ∘ representative) state targetBox

/-- Nonzero Gaussian lifts have the actual inherited all-edge spatial box
on THIS literal weighted-prefix current. The support is derived through
its original-Q joint/zero laws; it is not an added primitive premise. -/
theorem covered_speed_gaussian_actual_prefix_position_box
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state, packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
        (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence
        (fun edge => latticePosition (alpha
          (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
            (source.molecule.data.incidence.lineOfEdge (actualPrefixSourceEdge p output leaf no33B n edge)))))
        (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
          source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
            (source.molecule.data.incidence.lineOfEdge (actualPrefixSourceEdge p output leaf no33B n edge))) := by
  intro packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_joint p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  exact packet.1.support packet.2.zero G (actualBuildPrefixState output leaf no33B n d) joint _
    (fun original sourceNonzero => actual_prefix_original_gaussian_position_box p hd two f0
      finite output leaf no33B choices orientations schedule theta tau_same beta betaPositive
        q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n original sourceNonzero)
    H scalar state nonzero

/-- The SAME Gaussian prefix current has genuine regular contact and the
ORIGINAL strict physical clock windows. Both properties follow from the
original masked source, this current's joint/zero laws and its actual
frame reader; neither is a new numerical induction premise. -/
theorem covered_speed_gaussian_actual_prefix_source_support
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state, packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      (∀ atom, state ∈
        (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
      ∀ atom, state.2 atom ∈ Set.Ioo
        ((((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
            (input.tau.1 : ℝ))
        (((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
            (input.tau.1 : ℝ)) := by
  intro R packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_joint p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  let actualSupport := fun current : Definition73AllEdgeRealAssociatedVariables d R.data.incidence =>
    (∀ atom, current ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
    ∀ atom, current.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
          (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
          (input.tau.1 : ℝ))
  change actualSupport state
  refine packet.1.support packet.2.zero G (actualBuildPrefixState output leaf no33B n d)
    joint actualSupport ?_ H scalar state nonzero
  intro original sourceNonzero
  have nonzeroQ : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta original ≠ 0 := by
    intro zeroQ
    exact sourceNonzero (speed_gaussian_restored_zero_of_weighted_zero p hd two f0 finite
      output leaf no33B choices orientations schedule theta beta Bq alpha Cv q ell before
        highest original zeroQ)
  have regular := covered_weighted_graph_restored_nonzero_regular p hd two f0 finite output
    leaf no33B choices orientations schedule theta beta q ell before highest original nonzeroQ
  have clocks := covered_weighted_graph_restored_nonzero_clock p hd two f0 finite output leaf
    no33B choices orientations schedule theta beta q ell before highest original nonzeroQ
  have readback := actual_build_prefix_frame_source_readback output leaf no33B n d original regular
  refine ⟨readback.1, ?_⟩
  intro atom
  rw [readback.2.2 atom]
  exact clocks (R.atom atom)

/-- The SAME complete majorant reaches the original source of its actual
computed base leaf. The scalar and whole original state remain inside
this prefix lift. This is the exact final integral identity consumed by
the numerical fold, including an empty plan; it assumes no target rate or
finite-CPS estimate and selects no other continuation. -/
theorem covered_speed_gaussian_actual_terminal_integral
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let n := (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length - 1
    let valid : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0 := by dsimp only [n]; omega
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n valid
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
          theta (fun obs => G obs.2 * H obs.1 obs.2) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          ∫⁻ state, packet.1.lift (fun b original => G original * H b original) 1 state
            ∂actualSource R.data R.wf d p.epsilon := by
  intro n valid R packet G H
  have terminal := actual_build_prefix_terminal_spine output leaf no33B
  let current := packet.1.reindexSpine terminal
  have good := CPSAt.good_reindex terminal packet.1 p.epsilon
    (fun F => unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
      p.epsilon theta (fun obs => F obs.1 obs.2))
    (coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
      schedule theta beta) (actualBuildPrefixState output leaf no33B n d) packet.2
  have factor := good.factor (fun b original => G original * H b original)
  change unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
      theta (fun obs => G obs.2 * H obs.1 obs.2) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, current.lift (fun b original => G original * H b original) 1 state
        ∂actualSource R.data R.wf d p.epsilon at factor
  refine factor.trans ?_
  apply congrArg (fun value =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) * value)
  apply lintegral_congr
  intro state
  exact CPSAt.reindexSpine_lift terminal packet.1 _ 1 state

end
end Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint
