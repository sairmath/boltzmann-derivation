module

public import Boltzmann.Main.Section14ActualFullSourceLeadingResidualContactCover
public import Boltzmann.Main.Section14ActualLeadingFullSourceBridge
public import Boltzmann.HardSphere.Section14ActualContactOClassSumMajorant

/-!
# The actual leading residual on the original joint source

The residual is the complete actual mask minus the original O sign, times
the unchanged whole input Q and the same physical root test. The full
source keeps its free ends. Its true fixed-root boundary supplies the
paper leading guard, with the original numerical branch read back by the
source bridge. The leading contact cover is consumed on the original strict D restriction. Arbitrary
contact sets are estimated by a union inequality, so no extra event
measurability or integrability premise is required and the masses may be
infinite. The original epsilon prefactor occurs once.

The common contact mass is transported to the genuine Definition-5.11
representative. Only this nonnegative majorant is constant across the
permutation index. Its actual cardinality cancels the printed q!; no signed
tensor or mask is asserted to be invariant. The resulting concrete leading
residual class sum feeds the existing qualified-contact/error-class bound
in (5.85) and the leading part of (14.3)-(14.4), before rate estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualFullSourceLeadingResidualJointMajorant

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Section14ActualMixedMaskedJointReadback Section14ActualMixedAbsoluteJointBound
open Section14ActualFullSourceLeadingResidualContactCover Section14ActualQualifiedContactJointIso
open Section14ActualLeadingFullSourceBridge
open scoped NNReal ENNReal BigOperators

noncomputable section

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

private def originalRoot {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) : RootLine M.1.data.layers :=
  ⟨M.1.section14RootLine
      ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1),
    M.1.section14RootLine_isRoot
      ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1)⟩

private def rootPhase {parameters : Definition57Parameters} {ell d : ℕ}
    (M : Definition57ExactF parameters ell 1) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : PhasePoint d :=
  Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
    (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf (originalRoot M).1).1)

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)

/-- The same original root-tested residual, with the sign subtracted once
and every original bottom factor and strict clock-domain test inside Q. -/
def actualFullSourceLeadingResidualRootJointTest
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (test : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : ℝ :=
  if rootPhase M tau state ∈ test then
    (actualMixedOrbitMask M two supported permutation hd positive tau state - overlapAtomSign M.1.data) *
      M.1.data.section14InputQ tau g state
  else 0

private theorem residual_mask_abs_le_two
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    |actualMixedOrbitMask M two supported permutation hd positive tau state - overlapAtomSign M.1.data| ≤ 2 := by
  have sign : |overlapAtomSign M.1.data| = 1 := by
    rcases overlapAtomSign_eq_one_or_neg_one M.1.data with equal | equal <;> rw [equal] <;> norm_num
  calc
    _ ≤ |actualMixedOrbitMask M two supported permutation hd positive tau state| +
        |overlapAtomSign M.1.data| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add
      (actualMixedOrbitMask_abs_le_one M two supported permutation hd positive tau state) sign.le
    _ = 2 := by norm_num

private def pairEvent {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (test : Set (PhasePoint d))
    (pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge) :
    Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  if pair.1 ≠ pair.2 then
    ActualContactORegularExtensionMajorant.qualifiedContactRootEvent M.1.data
      ![pair.1, pair.2] M.1.wellFormed epsilon tau (originalRoot M) test
  else ∅

private theorem pairEvent_subset_domain {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (test : Set (PhasePoint d)) (pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge) :
    pairEvent M epsilon tau test pair ⊆
      {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} := by
  intro state member
  unfold pairEvent at member
  split_ifs at member with different
  · exact member.1
  · exact False.elim member

private theorem residual_zero_outside
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (test : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)
    (outside : state.2 ∉ definition73RealAssociatedTimeDomain M.1.data.layers tau) :
    actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g test state = 0 := by
  unfold actualFullSourceLeadingResidualRootJointTest MoleculeData.section14InputQ
  rw [ite_eq_right outside, mul_zero]
  split_ifs <;> rfl

private theorem residual_lintegral_eq_domain
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (test : Set (PhasePoint d))
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)) :
    (∫⁻ state, ENNReal.ofReal
      |actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g test state| ∂mu) =
    ∫⁻ state, ENNReal.ofReal
      |actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g test state|
      ∂mu.restrict {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} := by
  have measurableDomain : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain M.1.data.layers tau).preimage measurable_snd
  rw [← lintegral_indicator measurableDomain]
  apply lintegral_congr
  intro state
  by_cases member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}
  · rw [Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member,
      residual_zero_outside M two supported permutation hd positive tau g test state member,
      abs_zero, ENNReal.ofReal_zero]

/-- The actual per-permutation absolute residual mass on the unchanged
original scheduled joint law. Epsilon is outside exactly once. -/
def actualFullSourceLeadingResidualJointMass
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
    ∫⁻ state, ENNReal.ofReal
      |actualFullSourceLeadingResidualRootJointTest M two supported permutation hd positive tau g test state|
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon

/-- The common ordered-distinct-edge majorant keeps the genuine contact
event, the original root, whole Q, strict D and one epsilon factor. -/
def originalQualifiedContactPairMass {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ∑' pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge,
    if pair.1 ≠ pair.2 then
      qualifiedContactWholeQJointMass M.1.data M.1.wellFormed schedule presentations
        ![pair.1, pair.2] epsilon tau g (originalRoot M) test
    else 0

/-- Actual leading coverage is consumed here, rather than assumed as a
caller premise. No contact-set measurability or finite mass is required. -/
theorem actualFullSourceLeadingResidualJointMass_le_pairMass
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < earlier.clusterCap)
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) :
    actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau schedule presentations g test ≤
      2 * originalQualifiedContactPairMass M epsilon tau schedule presentations g test := by
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}
  let weight := fun state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence =>
    ENNReal.ofReal |M.1.data.section14InputQ tau g state|
  let events := pairEvent M epsilon tau test
  have covered := ae_actualFullSourceLeading_residual_qualifiedContact M two supported permutation
    agreement hasAtom rhoZero particleCap hd positive tau schedule presentations
  have pointwise : ∀ᵐ state ∂mu.restrict domain,
      ENNReal.ofReal |actualFullSourceLeadingResidualRootJointTest M two supported permutation
        hd positive tau g test state| ≤
      2 * (⋃ pair, events pair).indicator weight state := by
    filter_upwards [covered, ae_restrict_mem
      ((measurableSet_definition73RealAssociatedTimeDomain M.1.data.layers tau).preimage measurable_snd)]
      with state cover inDomain
    by_cases rootMember : rootPhase M tau state ∈ test
    · by_cases residual : |actualMixedOrbitMask M two supported permutation hd positive tau state -
          overlapAtomSign M.1.data| = 0
      · have zero : actualMixedOrbitMask M two supported permutation hd positive tau state -
            overlapAtomSign M.1.data = 0 := abs_eq_zero.mp residual
        simp only [actualFullSourceLeadingResidualRootJointTest, ite_eq_left rootMember, zero, zero_mul,
          abs_zero, ENNReal.ofReal_zero]
        exact bot_le
      · obtain ⟨edges, ownerDifferent, query, _, qualified⟩ := cover residual
        have different : edges 0 ≠ edges 1 := fun equal => ownerDifferent (congrArg _ equal)
        have pairMember : state ∈ events (edges 0, edges 1) := by
          change state ∈ pairEvent M epsilon tau test (edges 0, edges 1)
          rw [pairEvent, ite_eq_left different]
          refine ⟨inDomain, ?_, ?_⟩
          · change Kinetic.freeTransport ((M.1.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))
                (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf (originalRoot M).1).1) ∈ test
            rw [M.2.1.2.1.2]
            exact rootMember
          · refine ⟨query, ?_⟩
            have edgeRead : ![edges 0, edges 1] = edges := by funext i; fin_cases i <;> rfl
            rw [edgeRead]
            exact qualified
        have unionMember : state ∈ ⋃ pair, events pair := Set.mem_iUnion.mpr ⟨_, pairMember⟩
        rw [Set.indicator_of_mem unionMember]
        simp only [actualFullSourceLeadingResidualRootJointTest, ite_eq_left rootMember]
        change ENNReal.ofReal |(actualMixedOrbitMask M two supported permutation hd positive tau state -
            overlapAtomSign M.1.data) * M.1.data.section14InputQ tau g state| ≤
          2 * ENNReal.ofReal |M.1.data.section14InputQ tau g state|
        rw [abs_mul]
        calc
          _ ≤ ENNReal.ofReal ((2 : ℝ) * |M.1.data.section14InputQ tau g state|) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
              (residual_mask_abs_le_two M two supported permutation hd positive tau state) (abs_nonneg _))
          _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    · simp only [actualFullSourceLeadingResidualRootJointTest, ite_eq_right rootMember, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have massBound :
      (∫⁻ state, ENNReal.ofReal |actualFullSourceLeadingResidualRootJointTest M two supported permutation
        hd positive tau g test state| ∂mu.restrict domain) ≤
      2 * ∑' pair, ∫⁻ state in events pair, weight state ∂mu.restrict domain := by
    calc
      _ ≤ ∫⁻ state, 2 * (⋃ pair, events pair).indicator weight state ∂mu.restrict domain :=
        lintegral_mono_ae pointwise
      _ = 2 * ∫⁻ state, (⋃ pair, events pair).indicator weight state ∂mu.restrict domain :=
        lintegral_const_mul' 2 _ (by norm_num)
      _ ≤ 2 * ∫⁻ state in ⋃ pair, events pair, weight state ∂mu.restrict domain :=
        mul_le_mul_right (lintegral_indicator_le weight (⋃ pair, events pair)) _
      _ ≤ _ := mul_le_mul_right (lintegral_iUnion_le events weight) _
  have pairRead : ∀ pair,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
        (∫⁻ state in events pair, weight state ∂mu.restrict domain) =
      if pair.1 ≠ pair.2 then qualifiedContactWholeQJointMass M.1.data M.1.wellFormed
        schedule presentations ![pair.1, pair.2] epsilon tau g (originalRoot M) test else 0 := by
    intro pair
    rw [Measure.restrict_restrict_of_subset (pairEvent_subset_domain M epsilon tau test pair)]
    by_cases different : pair.1 ≠ pair.2
    · simp only [pairEvent, ite_eq_left different, qualifiedContactWholeQJointMass, weight, mu]
    · simp only [pairEvent, ite_eq_right different, Measure.restrict_empty, lintegral_zero_measure, mul_zero]
  unfold actualFullSourceLeadingResidualJointMass
  rw [residual_lintegral_eq_domain M two supported permutation hd positive tau g test mu]
  calc
    _ ≤ ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
        (2 * ∑' pair, ∫⁻ state in events pair, weight state ∂mu.restrict domain) :=
      mul_le_mul_right massBound _
    _ = 2 * originalQualifiedContactPairMass M epsilon tau schedule presentations g test := by
      rw [← mul_assoc, mul_comm _ (2 : ℝ≥0∞), mul_assoc, ← ENNReal.tsum_mul_left]
      unfold originalQualifiedContactPairMass
      exact congrArg (fun value : ℝ≥0∞ => 2 * value) (tsum_congr pairRead)

private theorem pairMass_iso
    {target : Definition57ExactF parameters ell 1}
    (iso : LabeledMoleculeIso M.1 target.1) {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (targetSchedule : target.1.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (measurableG : Measurable g) (test : Set (PhasePoint d)) :
    originalQualifiedContactPairMass M epsilon tau sourceSchedule sourcePresentations g test =
      originalQualifiedContactPairMass target epsilon tau targetSchedule targetPresentations g test := by
  let reindex := Equiv.prodCongr iso.dataIso.incidenceIso.edgeEquiv iso.dataIso.incidenceIso.edgeEquiv
  let targetWeight := fun pair : target.1.data.incidence.Edge × target.1.data.incidence.Edge =>
    if pair.1 ≠ pair.2 then qualifiedContactWholeQJointMass target.1.data target.1.wellFormed
      targetSchedule targetPresentations ![pair.1, pair.2] epsilon tau g (originalRoot target) test else 0
  unfold originalQualifiedContactPairMass
  calc
    _ = ∑' pair : M.1.data.incidence.Edge × M.1.data.incidence.Edge, targetWeight (reindex pair) := by
      apply tsum_congr
      intro pair
      have different : (reindex pair).1 ≠ (reindex pair).2 ↔ pair.1 ≠ pair.2 :=
        not_congr iso.dataIso.incidenceIso.edgeEquiv.injective.eq_iff
      by_cases distinct : pair.1 ≠ pair.2
      · simp only [targetWeight, ite_eq_left distinct, ite_eq_left (different.mpr distinct)]
        have mappedEdges : iso.dataIso.incidenceIso.edgeEquiv ∘ ![pair.1, pair.2] =
            ![(reindex pair).1, (reindex pair).2] := by
          funext i
          fin_cases i <;> rfl
        have transported := qualifiedContactWholeQJointMass_uniqueRoot_iso iso
          ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1)
          ((definition57RootLabelsAreInitialSegment_one_iff target.1).mp target.2.1.2.2.1)
          sourceSchedule targetSchedule sourcePresentations targetPresentations
          ![pair.1, pair.2] epsilon tau g measurableG test
        rw [mappedEdges] at transported
        exact transported
      · simp only [ite_eq_right distinct, targetWeight, ite_eq_right (fun h => distinct (different.mp h))]
    _ = _ := reindex.tsum_eq targetWeight

/-- A genuine unique-root representative isomorphism transports the common
contact bound. The event is retained, rather than replaced by whole D. -/
theorem actualFullSourceLeadingResidualJointMass_le_iso_pairMass
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < earlier.clusterCap)
    (permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
    {target : Definition57ExactF parameters ell 1} (iso : LabeledMoleculeIso M.1 target.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (targetSchedule : target.1.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g) (test : Set (PhasePoint d)) :
    actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau
      sourceSchedule sourcePresentations g test ≤
      2 * originalQualifiedContactPairMass target epsilon tau targetSchedule targetPresentations g test := by
  rw [← pairMass_iso M iso sourceSchedule targetSchedule sourcePresentations targetPresentations
    epsilon tau g measurableG test]
  exact actualFullSourceLeadingResidualJointMass_le_pairMass M two supported agreement hasAtom rhoZero particleCap permutation
    hd positive tau sourceSchedule sourcePresentations g test

private theorem normalized_nonroot_count :
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1.data.layers.nonrootLineNumber =
      M.1.data.incidence.particleLineNumber - 1 := by
  change M.1.data.layers.nonrootLineNumber = _
  exact nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc M.1 1 M.2.1.2.2.1

/-- The literal finite orbit average of actual residual masses. Every mask
keeps its own permutation slot; the printed denominator is unchanged. -/
def actualFullSourceLeadingResidualOrbitJointMass {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  (∑ permutation : NonrootLinePermutation
      (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1,
    actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau schedule presentations g test) /
      ((M.1.data.incidence.particleLineNumber - 1).factorial : ℝ≥0∞)

/-- Only the common nonnegative pair majorant is averaged as a constant.
No invariance of a signed orbit term is used in cancelling q!. -/
theorem actualFullSourceLeadingResidualOrbitJointMass_le_pairMass
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    (hasAtom : Nonempty M.1.data.incidence.Atom)
    (rhoZero : M.1.data.incidence.recollisionNumber M.1.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.1.data.incidence.lineCount < earlier.clusterCap)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) :
    actualFullSourceLeadingResidualOrbitJointMass M two supported hd positive tau schedule presentations g test ≤
      2 * originalQualifiedContactPairMass M epsilon tau schedule presentations g test := by
  have summed :
      (∑ permutation : NonrootLinePermutation
          (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1,
        actualFullSourceLeadingResidualJointMass M two supported permutation hd positive tau schedule presentations g test) ≤
      ∑ _ : NonrootLinePermutation
          (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1,
        2 * originalQualifiedContactPairMass M epsilon tau schedule presentations g test :=
    Finset.sum_le_sum (fun permutation _ =>
      actualFullSourceLeadingResidualJointMass_le_pairMass M two supported agreement hasAtom rhoZero particleCap permutation
        hd positive tau schedule presentations g test)
  unfold actualFullSourceLeadingResidualOrbitJointMass
  apply (ENNReal.div_le_div_right summed _).trans_eq
  rw [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card,
    normalized_nonroot_count M, nsmul_eq_mul, mul_comm]
  exact ENNReal.mul_div_cancel_right
    (by exact_mod_cast Nat.factorial_ne_zero (M.1.data.incidence.particleLineNumber - 1))
    (ENNReal.natCast_ne_top _)

private def canonicalPairMass (cls : Definition511T parameters ell) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
    originalQualifiedContactPairMass (Quotient.out cls) epsilon tau
      (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
      (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily g test
  else 0

private theorem canonicalParticleCount (cls : Definition511T parameters ell) :
    definition537Definition511FParticleCount cls = (Quotient.out cls).1.data.incidence.particleLineNumber := by
  calc
    _ = definition537Definition511FParticleCount
        (definition511FClass parameters ell 1 (Quotient.out cls)) :=
      congrArg definition537Definition511FParticleCount (Quotient.out_eq cls).symm
    _ = _ := definition537Definition511FParticleCount_mk _

private theorem canonical_nonroot_count (cls : Definition511T parameters ell) :
    (Quotient.out cls).1.data.layers.nonrootLineNumber = definition537Definition511FParticleCount cls - 1 := by
  rw [canonicalParticleCount]
  exact nonrootLineNumber_eq_particleLineNumber_sub_of_rootLabelSet_eq_Icc
    (Quotient.out cls).1 1 (Quotient.out cls).2.1.2.2.1

private theorem canonicalPairSum_eq_contactOrbitPairSum {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) :
    (∑' cls : Definition511T parameters ell, canonicalPairMass cls epsilon tau g test) =
      Section14ActualContactOClassSumMajorant.contactOrbitPairSum parameters ell epsilon tau g test := by
  unfold Section14ActualContactOClassSumMajorant.contactOrbitPairSum
  apply tsum_congr
  intro cls
  have constant :
      (∑ _ : NonrootLinePermutation (Quotient.out cls).1,
        canonicalPairMass cls epsilon tau g test) /
        ((definition537Definition511FParticleCount cls - 1).factorial : ℝ≥0∞) =
      canonicalPairMass cls epsilon tau g test := by
    rw [Finset.sum_const, Finset.card_univ, NonrootLinePermutation.card,
      canonical_nonroot_count, nsmul_eq_mul, mul_comm]
    exact ENNReal.mul_div_cancel_right
      (by exact_mod_cast Nat.factorial_ne_zero (definition537Definition511FParticleCount cls - 1))
      (ENNReal.natCast_ne_top _)
  rw [← constant]
  congr 1
  apply Finset.sum_congr rfl
  intro permutation _
  by_cases support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · rw [canonicalPairMass, ite_eq_left support]
    unfold originalQualifiedContactPairMass
    apply tsum_congr
    intro pair
    change (if pair.1 ≠ pair.2 then _ else 0) =
      (if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
        (if pair.1 ≠ pair.2 then _ else 0) else 0)
    rw [ite_eq_left support]
    rfl
  · rw [canonicalPairMass, ite_eq_right support]
    symm
    calc
      _ = ∑' _ : (Quotient.out cls).1.data.incidence.Edge ×
          (Quotient.out cls).1.data.incidence.Edge, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro pair
        change (if (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
          then _ else (0 : ℝ≥0∞)) = 0
        rw [ite_eq_right support]
      _ = 0 := tsum_zero

/-- The actual leading residual sum over the original Definition-5.11
classes, retaining all permutation masks and the original q! in each row.
The positive-atom branch uses the genuine boundary's frozen leading
predicate. The source bridge identifies it with original rho=0 and the
original strict particle cutoff; the original full source is never given
a fixed-root qualification. -/
def actualFullSourceLeadingResidualClassJointMass
    (earlier : MoleculeData.Definition320TParameters) {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) : ℝ≥0∞ :=
  ∑' cls : Definition511T parameters ell,
    if support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0 then
      if hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom then
        if Section14ActualLeadingRepresentative earlier (Quotient.out cls).1.data.incidence.atomCount
            (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom) then
          actualFullSourceLeadingResidualOrbitJointMass (Quotient.out cls) two support hd positive tau
            (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
            (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily g test
        else 0
      else 0
    else 0

/-- Genuine leading coverage, whole-source contact integration and the
common-majorant q! cancellation supply the existing concrete class sum. -/
theorem actualFullSourceLeadingResidualClassJointMass_le_contactOrbitPairSum
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (test : Set (PhasePoint d)) :
    actualFullSourceLeadingResidualClassJointMass (parameters := parameters) (ell := ell) two earlier
        hd positive tau g test ≤
      2 * Section14ActualContactOClassSumMajorant.contactOrbitPairSum parameters ell epsilon tau g test := by
  rw [← canonicalPairSum_eq_contactOrbitPairSum epsilon tau g test, ← ENNReal.tsum_mul_left]
  unfold actualFullSourceLeadingResidualClassJointMass
  apply ENNReal.tsum_le_tsum
  intro cls
  by_cases support : (Quotient.out cls).1.data.IsFull ∧ (Quotient.out cls).1.data.incidence.linkCount = 0
  · rw [dite_eq_left support]
    by_cases hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom
    · rw [dite_eq_left hasAtom]
      by_cases leading : Section14ActualLeadingRepresentative earlier
          (Quotient.out cls).1.data.incidence.atomCount
          (actualLeadingFullSourceBoundary (Quotient.out cls) support hasAtom)
      · rw [ite_eq_left leading, canonicalPairMass, ite_eq_left support]
        have branch := (actualLeadingFullSourceBoundary_leading_iff
          (Quotient.out cls) support hasAtom earlier agreement).mp leading
        exact actualFullSourceLeadingResidualOrbitJointMass_le_pairMass (Quotient.out cls) two support
          agreement hasAtom branch.1 branch.2 hd positive tau
          (Quotient.out cls).1.wellFormed.parentAcyclic.definition73AtomLinearization
          (Quotient.out cls).1.wellFormed.definition73AtomBranchPresentationFamily g test
      · rw [ite_eq_right leading]
        exact bot_le
    · rw [dite_eq_right hasAtom]
      exact bot_le
  · rw [dite_eq_right support]
    exact bot_le

/-- The concrete leading residual mass is bounded by original exact-error
whole-Q classes. Coverage and the creation preimage bound are both proved
sources; no rate, finite mass or supplied residual bound is a premise. -/
theorem actualFullSourceLeadingResidualClassJointMass_le_errorWholeQClassSum
    {earlier : MoleculeData.Definition320TParameters}
    (agreement : Definition57320ExactTParameterAgreement parameters ell earlier)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (measurableG : Measurable g)
    (test : Set (PhasePoint d)) (measurableTest : MeasurableSet test) :
    actualFullSourceLeadingResidualClassJointMass (parameters := parameters) (ell := ell) two earlier
        hd positive tau g test ≤
      (4 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOClassSumMajorant.errorWholeQClassSum earlier epsilon tau g test := by
  calc
    _ ≤ 2 * Section14ActualContactOClassSumMajorant.contactOrbitPairSum
        parameters ell epsilon tau g test :=
      actualFullSourceLeadingResidualClassJointMass_le_contactOrbitPairSum two agreement hd positive tau g test
    _ ≤ 2 * ((2 * (earlier.exactTAtomBound + 1) : ℝ≥0∞) *
        Section14ActualContactOClassSumMajorant.errorWholeQClassSum earlier epsilon tau g test) :=
      mul_le_mul_right
        (Section14ActualContactOClassSumMajorant.contactOrbitPairSum_le_errorWholeQClassSum
          agreement hd epsilon positive tau g measurableG test measurableTest) _
    _ = _ := by ring

end
end Boltzmann.Main.Section14ActualFullSourceLeadingResidualJointMajorant
