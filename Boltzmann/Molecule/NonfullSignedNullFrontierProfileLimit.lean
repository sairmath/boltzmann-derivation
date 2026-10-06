module

public import Boltzmann.Molecule.NonfullNullFrontierProfileLimit

/-!
# Signed compact tests with actual source-null frontiers


Locked Definition7.3/(7.6) and Remark7.4, printed64--65. This removes
only the nonnegativity of the joint compact test in the established
null-frontier profile limit. Write Q = (|Q| + Q) - |Q|; both terms are
nonnegative, continuous and compactly supported. All indicator-source
and positive-scale integrability are derived before integral subtraction.
The SAME event, actual joint source, original profiles, fixed labels,
signed clocks and common real scale remain unchanged. Actual source-null
frontier is still required; no arbitrary Borel or every-fixed law follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- Signed compact joint tests admit the SAME measurable indicator when
its frontier is null for the actual regular source. No L1 is assumed. -/
theorem tendsto_compact_indicator_of_null_frontier
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M))
    (measurableEvent : MeasurableSet event)
    (boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        (frontier event) = 0)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input, event.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))))
      atTop (𝓝 (∫ input, event.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let source := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale)
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
  let plus : X → ℝ := fun input => |Q input| + Q input
  let minus : X → ℝ := fun input => |Q input|
  have plusContinuous : Continuous plus := continuousQ.abs.add continuousQ
  have minusContinuous : Continuous minus := continuousQ.abs
  have plusCompact : HasCompactSupport plus := compactQ.abs.add compactQ
  have minusCompact : HasCompactSupport minus := compactQ.abs
  have plusNonnegative (input : X) : 0 ≤ plus input := by
    dsimp only [plus]
    have bound := neg_abs_le (Q input)
    linarith
  have minusNonnegative (input : X) : 0 ≤ minus input := abs_nonneg _
  have split (input : X) :
      event.indicator Q input = event.indicator plus input - event.indicator minus input := by
    by_cases member : input ∈ event
    · simp only [Set.indicator_of_mem member, plus, minus]
      ring
    · simp only [Set.indicator_of_notMem member, sub_self]
  have sourceL1 (f : X → ℝ) (continuousF : Continuous f) (compactF : HasCompactSupport f) :
      Integrable (event.indicator f) source :=
    (integrable_nonfullFixedRegularJointMeasure_compact
      schedule hpath presentations epsilon f continuousF compactF).indicator measurableEvent
  have ordinaryL1 (f : X → ℝ) (continuousF : Continuous f) (compactF : HasCompactSupport f)
      {scale : ℝ} (positiveScale : 0 < scale) :
      Integrable (fun input => event.indicator f input * weight scale input) ordinary := by
    have original := integrable_scaledProfileFluxProduct_nonfull_joint
      schedule hpath presentations he f continuousF compactF
      profiles nonnegative unitMass positiveScale
    apply (original.indicator measurableEvent).congr
    exact Filter.Eventually.of_forall fun input => by
      by_cases member : input ∈ event <;> simp [Set.indicator, member, weight]
  have limitPlus := NonfullNullFrontierProfileLimit.tendsto_nonnegative_compact_indicator_of_null_frontier
    schedule hpath presentations hd he event measurableEvent boundaryNull
    plus plusContinuous plusCompact plusNonnegative profiles nonnegative compactProfiles unitMass
  have limitMinus := NonfullNullFrontierProfileLimit.tendsto_nonnegative_compact_indicator_of_null_frontier
    schedule hpath presentations hd he event measurableEvent boundaryNull
    minus minusContinuous minusCompact minusNonnegative profiles nonnegative compactProfiles unitMass
  have target : (∫ input, event.indicator plus input ∂source) -
      (∫ input, event.indicator minus input ∂source) = ∫ input, event.indicator Q input ∂source := by
    rw [← integral_sub (sourceL1 plus plusContinuous plusCompact)
      (sourceL1 minus minusContinuous minusCompact)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun input => (split input).symm)
  have limit := limitPlus.sub limitMinus
  change Tendsto (fun scale : ℝ =>
    (∫ input, event.indicator plus input * weight scale input ∂ordinary) -
    (∫ input, event.indicator minus input * weight scale input ∂ordinary))
    atTop (𝓝 ((∫ input, event.indicator plus input ∂source) -
      (∫ input, event.indicator minus input ∂source))) at limit
  rw [target] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  rw [← integral_sub (ordinaryL1 plus plusContinuous plusCompact positiveScale)
    (ordinaryL1 minus minusContinuous minusCompact positiveScale)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun input => by
    change event.indicator plus input * weight scale input -
      event.indicator minus input * weight scale input =
      event.indicator Q input * weight scale input
    rw [split input, sub_mul])

end

end Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit
