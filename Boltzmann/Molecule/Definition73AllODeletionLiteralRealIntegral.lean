module

public import Boltzmann.Molecule.Definition73AllODeletionLiteralIntegral

/-!
# Actual all-O literal-input real integral comparison

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11 and 3.22,
printed pages 28--29 and 32--33; Definition 7.3, equations (7.5)--(7.8),
and Definition 8.10 with Proposition 8.13, printed pages 64--73.
The maps and terminal input are constructed from the ACTUAL complete
O-deletion sequence, not from per-step compatibility or integral hypotheses.
Original bottom ends, links, normalized particles, layer values, minus
shifts and the integer epsilon factor are retained. Target fullness and
regularity follow from source data; target choices are not aligned by fiat.
This remains the regular-only all-bottom theory, not unrestricted Delta,
arbitrary fixed-end operators, physical acceptance or full Proposition 8.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private theorem literalInput_nonnegative
    {data : MoleculeData} {d : ℕ} (hwell : data.WellFormed) (hfull : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (factor : AdmissibleInitialLinkFactor (d := d) hwell labels epsilon)
    (positive : 0 < epsilon) (input : Definition73RealAssociatedVariables d data.incidence) :
    0 ≤ definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input := by
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  split_ifs
  · exact definition73LiteralEquation78BottomWeight_nonneg lowest labels tau fA factor positive _
  · exact le_rfl

/-- Actual literal-Q regular real-integral domination. Target L1 supplies
source L1 through the exact event carrier, before any real integral is used. -/
theorem definition73FullRegularAssociatedIntegral_literalEquation78_le
    {source target : MoleculeData} {d : ℕ}
    (deletion : AllODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (positive : 0 < epsilon)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hQ : Integrable (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.transportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)))
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon)) :
    sourceSchedule.definition73FullRegularAssociatedIntegral hfull
        deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor)) ≤
      targetSchedule.definition73FullRegularAssociatedIntegral (deletion.target_isFull hfull)
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
            (by simpa only [← deletion.bounds_eq] using lowest)
            (deletion.transportNormalizedLineLabeling labels) tau fA
            (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor))) := by
  let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
    by simpa only [← deletion.bounds_eq] using lowest
  let targetFactor := deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor
  have sourceL1 := deletion.integrable_definition73RealTimeZeroExtension_literalEquation78_of_target
    hfull lowest labels tau fA epsilon factor sourceSchedule targetSchedule
    sourcePresentations targetPresentations hQ
  have sourcePositive := literalInput_nonnegative deletion.source_wellFormed
    hfull lowest labels tau fA factor positive
  have targetPositive := literalInput_nonnegative deletion.target_wellFormed
    (deletion.target_isFull hfull) targetLowest
    (deletion.transportNormalizedLineLabeling labels) tau fA targetFactor positive
  have bound := deletion.definition73FullRegularAssociatedLIntegral_literalEquation78_le
    hfull lowest labels tau fA epsilon factor sourceSchedule targetSchedule
    sourcePresentations targetPresentations
  rw [← sourceSchedule.ofReal_definition73FullRegularAssociatedIntegral hfull
      deletion.source_wellFormed.linePathWellFormed sourcePresentations positive
      sourceL1 (Filter.Eventually.of_forall sourcePositive),
    ← targetSchedule.ofReal_definition73FullRegularAssociatedIntegral (deletion.target_isFull hfull)
      deletion.target_wellFormed.linePathWellFormed targetPresentations positive
      hQ (Filter.Eventually.of_forall targetPositive)] at bound
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp bound
  exact mul_nonneg (le_of_lt (zpow_pos positive _)) (integral_nonneg targetPositive)

end

end Boltzmann.Molecule.AllODeletion
