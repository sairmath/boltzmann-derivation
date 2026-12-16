module

public import Boltzmann.Main.Section14ActualMixedMaskedJointReadback
public import Boltzmann.Molecule.Section14ActualInputIntegrability

/-!
# Absolute whole-input domination of the actual mixed orbit

The complete actual multiplier contains its O sign, BODY, ordered contact
and AL-prime exactly once. Each unsigned factor is an indicator or a finite
product of indicators. Its absolute value is therefore at most one on
every input, independently of any geometric-history exceptional set.

The original scheduled regular joint law, all bottom inputs, physical root
at ell*tau and original epsilon factor are retained. The ENNReal bound
allows infinity but explicitly restricts its right side to the original
strict associated time domain. Thus it supplies whole-Q domination, not a
paid clock or subleading budget. Genuine measurable L1 input additionally
gives the original signed root-set integral bound through the published
masked-joint readback. No fixed-fiber AE restriction is used.

Consumer: the original native subleading terms in (14.3)-(14.4), before
their actual cut, flux and Gaussian rates are integrated and summed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualMixedAbsoluteJointBound

open Classical MeasureTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open Section5ActualAE.Topological Section14ActualSingleOOrbit
open Section14ActualMixedMaskedJointReadback Section14ActualInputIntegrability
open scoped NNReal ENNReal BigOperators

noncomputable section

private theorem marked_component_weight_abs_le_one
    {N layer s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N layer s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (previous : Finset ℕ)
    (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (part : Option (Definition514SingleRoot
      ((canonicalSourceSplit split).retainedOwnerMolecule small) previous))
    (initial : Definition51FullConfiguration d N) :
    |markedActualComponentLocalWeight split small previous roots hd positive tau part initial| ≤ 1 := by
  have allowed : |markedActualAllowedMultiplier (canonicalSourceSplit split) small previous
      hd positive tau.1 initial part| ≤ 1 := by
    unfold markedActualAllowedMultiplier
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro overlap _
      exact abs_nonneg _
    · intro overlap _
      unfold restrictedCBaseNoninteractionFactor definition57PropositionIndicator
      split_ifs <;> norm_num
  unfold markedActualComponentLocalWeight
  simp only [abs_mul, overlapAtomSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (mul_le_mul ?_ allowed (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans
    (by norm_num : (1 : ℝ) * 1 ≤ 1)
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans
    (by norm_num : (1 : ℝ) * 1 ≤ 1)
  · unfold clusterSupportIndicator
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀
    · intro cluster _
      exact abs_nonneg _
    · intro cluster _
      split_ifs <;> norm_num
  · unfold definition57PropositionIndicator
    split_ifs <;> norm_num

private theorem marked_native_weight_abs_le_one
    {N layer s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N layer s parameters fits)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (previous : Finset ℕ)
    (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (part : Option (Definition514SingleRoot
      ((canonicalSourceSplit split).retainedOwnerMolecule small) previous))
    (initial : Configuration d
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit split).retainedOwnerMolecule small) previous part).molecule.data.incidence.lineCount) :
    |markedActualNativeLocalWeight split small previous roots hd positive tau part initial| ≤ 1 := by
  unfold markedActualNativeLocalWeight
  exact marked_component_weight_abs_le_one split small previous roots hd positive tau part _

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1,
    (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)

private def originalRootPhase {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : PhasePoint d :=
  Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
    (state.1 (M.1.wellFormed.lineEndWellFormed.topEndOf
      (M.1.section14RootLine
        ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1))).1)

private theorem originalRootPhase_measurable {d : ℕ} (tau : PositiveLayerWidth) :
    Measurable (originalRootPhase M (d := d) tau) :=
  (Kinetic.measurable_freeTransport ((ell : ℝ) * (tau.1 : ℝ))).comp
    ((measurable_pi_apply (M.1.wellFormed.lineEndWellFormed.topEndOf
      (M.1.section14RootLine
        ((definition57RootLabelsAreInitialSegment_one_iff M.1).mp M.2.1.2.2.1))).1).comp
      measurable_fst)

private def originalDomain {d : ℕ} (tau : PositiveLayerWidth) :
    Set (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :=
  {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}

private theorem originalDomain_measurable {d : ℕ} (tau : PositiveLayerWidth) :
    MeasurableSet (originalDomain M (d := d) tau) :=
  (measurableSet_definition73RealAssociatedTimeDomain M.1.data.layers tau).preimage measurable_snd

/-- The unchanged absolute whole input, with its original physical root
test. The original strict D indicator is still inside section14InputQ. -/
def actualMixedOrbitAbsoluteRootInput {d : ℕ} (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) : ℝ :=
  if originalRootPhase M tau state ∈ s then |M.1.data.section14InputQ tau g state| else 0

private theorem absoluteRootInput_zero_outside {d : ℕ} (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)
    (outside : state ∉ originalDomain M tau) :
    actualMixedOrbitAbsoluteRootInput M tau g s state = 0 := by
  have notIn : state.2 ∉ definition73RealAssociatedTimeDomain M.1.data.layers tau := outside
  unfold actualMixedOrbitAbsoluteRootInput MoleculeData.section14InputQ
  rw [ite_eq_right notIn, abs_zero]
  split_ifs <;> rfl

private theorem absoluteRootInput_integrable {d : ℕ} (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (actualMixedOrbitAbsoluteRootInput M tau g s)
      (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  have inputL1 := integrable_section14InputQ_joint M.1.data schedule
    M.1.wellFormed.linePathWellFormed presentations epsilon tau g gMeasurable gIntegrable
  change Integrable
    ({state | originalRootPhase M tau state ∈ s}.indicator
      (fun state => |M.1.data.section14InputQ tau g state|)) _
  exact inputL1.abs.indicator (hs.preimage (originalRootPhase_measurable M tau))

private theorem lintegral_absoluteRootInput_eq_wholeDomain {d : ℕ}
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)) :
    (∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state) ∂mu) =
      ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
        ∂mu.restrict (originalDomain M tau) := by
  rw [← lintegral_indicator (originalDomain_measurable M tau)]
  apply lintegral_congr
  intro state
  by_cases member : state ∈ originalDomain M tau
  · rw [Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member, absoluteRootInput_zero_outside M tau g s state member,
      ENNReal.ofReal_zero]

private theorem integral_absoluteRootInput_eq_wholeDomain {d : ℕ}
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (s : Set (PhasePoint d))
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)) :
    (∫ state, actualMixedOrbitAbsoluteRootInput M tau g s state ∂mu) =
      ∫ state, actualMixedOrbitAbsoluteRootInput M tau g s state
        ∂mu.restrict (originalDomain M tau) := by
  rw [← integral_indicator (originalDomain_measurable M tau)]
  apply integral_congr_ae
  exact ae_of_all _ fun state => by
    by_cases member : state ∈ originalDomain M tau
    · rw [Set.indicator_of_mem member]
    · rw [Set.indicator_of_notMem member, absoluteRootInput_zero_outside M tau g s state member]

/-- The actual sign/BODY/ordered/AL-prime mask has absolute value at most
one on every original state. This is algebraic, with no AE slice argument. -/
theorem actualMixedOrbitMask_abs_le_one {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    |actualMixedOrbitMask M two supported permutation hd positive tau state| ≤ 1 := by
  let p := actualSingleOOrbitPresentation M two supported permutation
  let split := actualRealizedPairSplit two p.pair
  let roots := actualRealizedPairSplit_hasPaperRoots two p.pair
  let initial := (p.noneIso.dataIso.configurationEquiv d).symm
    (actualMixedOrbitPhysicalInitial M tau state)
  change |markedActualNativeLocalWeight split p.small p.markedNone.previousLabels roots
    hd positive tau none initial| ≤ 1
  exact marked_native_weight_abs_le_one split p.small p.markedNone.previousLabels roots
    hd positive tau none initial

/-- Pointwise domination retains the same root test, strict time domain,
original permutation and every bottom factor of the complete input. -/
theorem actualMixedOrbitRootJointTest_abs_le {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (s : Set (PhasePoint d))
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence) :
    |actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state| ≤
      actualMixedOrbitAbsoluteRootInput M tau g s state := by
  change |if originalRootPhase M tau state ∈ s then
    actualMixedOrbitMask M two supported permutation hd positive tau state *
      M.1.data.section14InputQ tau g state else 0| ≤ _
  unfold actualMixedOrbitAbsoluteRootInput
  by_cases member : originalRootPhase M tau state ∈ s
  · simp only [ite_eq_left member, abs_mul]
    exact (mul_le_mul_of_nonneg_right
      (actualMixedOrbitMask_abs_le_one M two supported permutation hd positive tau state)
      (abs_nonneg _)).trans_eq (one_mul _)
  · simpa only [ite_eq_right member, abs_zero] using (le_rfl : (0 : ℝ) ≤ 0)

/-- The ENNReal whole-joint bound requires no measurability or L1 of g
and allows infinity. Its right side is explicitly the original whole D
restriction, not an unwindowed mass asserted to satisfy a rate budget. -/
theorem actualMixedOrbitRootJointTest_lintegral_abs_le {d : ℕ}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (s : Set (PhasePoint d)) :
    ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
      (∫⁻ state, ENNReal.ofReal
        |actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state|
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
      ENNReal.ofReal (associatedIntegralEpsilonFactor d M.1.data epsilon) *
        ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
          ∂(schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
            {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} := by
  have bound : (∫⁻ state, ENNReal.ofReal
      |actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state|
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ≤
        ∫⁻ state, ENNReal.ofReal (actualMixedOrbitAbsoluteRootInput M tau g s state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
    lintegral_mono fun state => ENNReal.ofReal_le_ofReal
      (actualMixedOrbitRootJointTest_abs_le M two supported permutation hd positive tau g s state)
  rw [lintegral_absoluteRootInput_eq_wholeDomain M tau g s] at bound
  exact mul_le_mul_right bound _

/-- Genuine original g measurability and L1 produce the right-side L1.
The published masked-joint law then bounds the same actual signed orbit
on every measurable physical root set, with epsilon outside exactly once. -/
theorem actualMixedOrbit_rootSet_abs_le_input {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (g : PhasePoint d → ℝ) (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    Integrable (actualMixedOrbitAbsoluteRootInput M tau g s)
        ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau}) ∧
      |∫ phase in s, actualSingleOrbitTensorRow M two supported permutation
        hd positive tau g phase ∂volume| ≤
        associatedIntegralEpsilonFactor d M.1.data epsilon *
          ∫ state, actualMixedOrbitAbsoluteRootInput M tau g s state
            ∂(schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
              {state | state.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau} := by
  have inputL1 := absoluteRootInput_integrable M tau schedule presentations epsilon
    g gMeasurable gIntegrable s hs
  have readback := actualMixedOrbit_maskedJoint_readback M two supported permutation
    hd positive tau schedule presentations g gMeasurable gIntegrable s hs
  have integralBound : |∫ state,
      actualMixedOrbitRootJointTest M two supported permutation hd positive tau g s state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon| ≤
      ∫ state, actualMixedOrbitAbsoluteRootInput M tau g s state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    apply abs_integral_le_integral_abs.trans
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) inputL1
      (ae_of_all _ fun state =>
        actualMixedOrbitRootJointTest_abs_le M two supported permutation hd positive tau g s state)
  rw [integral_absoluteRootInput_eq_wholeDomain M tau g s] at integralBound
  refine ⟨inputL1.restrict, ?_⟩
  rw [readback.2, abs_mul, abs_of_nonneg (associatedIntegralEpsilonFactor_pos positive).le]
  exact mul_le_mul_of_nonneg_left integralBound (associatedIntegralEpsilonFactor_pos positive).le

end
end Boltzmann.Main.Section14ActualMixedAbsoluteJointBound
