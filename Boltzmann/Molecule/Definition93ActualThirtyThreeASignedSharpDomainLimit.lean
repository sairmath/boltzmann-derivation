import Boltzmann.Molecule.Definition93ActualThirtyThreeASharpDomainProfileLimit
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Signed compact sharp-domain profile limit on the original whole33A source



Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed 64--65,
and Proposition 9.3(1), printed 78--79. The nonnegative sharp-D joint limit
is applied to the positive and negative parts of the SAME signed test.
Both parts remain continuous and compactly supported. Actual-source L1
and ordinary-volume L1 of the positive-scale sharp approximants are
derived before integral subtraction. Their difference restores the exact
original Q, original time domain, profile scale and fixed coordinates.

No integrability, source-law, boundary-nullity or nonnegativity premise
is added for Q. The profiles retain their existing nonnegative compact
unit-mass scope. This is a joint regular-source limit, not a physical
Delta identity or a pointwise conditional law at every fixed parameter.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASignedSharpDomainLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- Signed continuous compact joint tests converge at the SAME single
profile scale with the literal original strict-D indicator. -/
theorem tendsto_compact_sharp_domain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input,
        {input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence |
          input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (∫ input,
        {input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence |
          input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let M := data.incidence
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let event : Set X := {input |
    input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let source := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale)
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
  let positive : X → ℝ := fun input => max (Q input) 0
  let negative : X → ℝ := fun input => max (-Q input) 0
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator Q input * weight scale input ∂ordinary)
    atTop (𝓝 (∫ input, event.indicator Q input ∂source))
  have continuousPositive : Continuous positive := continuousQ.max continuous_const
  have continuousNegative : Continuous negative := continuousQ.neg.max continuous_const
  have compactPositive : HasCompactSupport positive :=
    compactQ.comp_left (g := fun value : ℝ => max value 0) (by simp)
  have compactNegative : HasCompactSupport negative :=
    compactQ.comp_left (g := fun value : ℝ => max (-value) 0) (by simp)
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      (measurable_snd.comp measurable_fst)
  have sharpSplit (input : X) :
      event.indicator Q input =
        event.indicator positive input - event.indicator negative input := by
    by_cases member : input ∈ event
    · simp only [Set.indicator_of_mem member]
      exact (max_zero_sub_max_neg_zero_eq_self (Q input)).symm
    · simp only [Set.indicator_of_notMem member, sub_self]
  have sourcePositiveL1 : Integrable (event.indicator positive) source :=
    (integrable_nonfullFixedRegularJointMeasure_compact schedule
      wellFormed.linePathWellFormed presentations epsilon positive
      continuousPositive compactPositive).indicator eventMeasurable
  have sourceNegativeL1 : Integrable (event.indicator negative) source :=
    (integrable_nonfullFixedRegularJointMeasure_compact schedule
      wellFormed.linePathWellFormed presentations epsilon negative
      continuousNegative compactNegative).indicator eventMeasurable
  have sourceSplit : (∫ input, event.indicator Q input ∂source) =
      (∫ input, event.indicator positive input ∂source) -
        (∫ input, event.indicator negative input ∂source) := by
    calc
      _ = ∫ input,
          event.indicator positive input - event.indicator negative input ∂source :=
        integral_congr_ae (Filter.Eventually.of_forall sharpSplit)
      _ = _ := integral_sub sourcePositiveL1 sourceNegativeL1
  have weightedSharpL1 (test : X → ℝ) (continuousTest : Continuous test)
      (compactTest : HasCompactSupport test) (scale : ℝ) (positiveScale : 0 < scale) :
      Integrable (fun input => event.indicator test input * weight scale input) ordinary := by
    have uncut : Integrable (fun input => test input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        wellFormed.linePathWellFormed presentations he test continuousTest compactTest
        profiles nonnegative unitMass positiveScale
    apply (uncut.indicator eventMeasurable).congr
    apply Filter.Eventually.of_forall
    intro input
    by_cases member : input ∈ event <;> simp [Set.indicator, member]
  have positiveLimit :=
    ActualThirtyThreeASharpDomainProfileLimit.tendsto_nonnegative_compact_sharp_domain
      data wellFormed regular shape seven presentations schedule tau hd he positive
      continuousPositive compactPositive (fun input => le_max_right (Q input) 0)
      profiles nonnegative compactProfiles unitMass
  have negativeLimit :=
    ActualThirtyThreeASharpDomainProfileLimit.tendsto_nonnegative_compact_sharp_domain
      data wellFormed regular shape seven presentations schedule tau hd he negative
      continuousNegative compactNegative (fun input => le_max_right (-Q input) 0)
      profiles nonnegative compactProfiles unitMass
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator positive input * weight scale input ∂ordinary)
    atTop (𝓝 (∫ input, event.indicator positive input ∂source)) at positiveLimit
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator negative input * weight scale input ∂ordinary)
    atTop (𝓝 (∫ input, event.indicator negative input ∂source)) at negativeLimit
  have differenceLimit := positiveLimit.sub negativeLimit
  rw [← sourceSplit] at differenceLimit
  apply differenceLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  have positiveL1 := weightedSharpL1 positive continuousPositive compactPositive scale positiveScale
  have negativeL1 := weightedSharpL1 negative continuousNegative compactNegative scale positiveScale
  calc
    _ = ∫ input,
        event.indicator positive input * weight scale input -
          event.indicator negative input * weight scale input ∂ordinary :=
      (integral_sub positiveL1 negativeL1).symm
    _ = ∫ input, event.indicator Q input * weight scale input ∂ordinary := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro input
      dsimp only
      rw [sharpSplit input, sub_mul]

end

end Boltzmann.Molecule.ActualThirtyThreeASignedSharpDomainLimit
