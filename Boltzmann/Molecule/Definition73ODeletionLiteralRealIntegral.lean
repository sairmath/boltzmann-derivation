module

public import Boltzmann.Molecule.Definition73ODeletionLiteralIntegral

/-!
# Real regular integral comparison for the actual literal equation-(7.8) input

Locked source: arXiv:2408.07818v3, (3.9), (7.5)--(7.8) and
Proposition 8.13, printed pp. 32--33, 64--67 and 72.

Use the EXISTING real-time zero extension of the literal input on both
original full-real associated carriers. The actual target labels, initial
factor and density shifts are transported exactly by the preceding
modules. Target literal-Q integrability gives source integrability through
the proved exact event criterion, before the real integral is evaluated.

For positive epsilon the original admissible link factor is positive, and
the literal absolute density factors and whole-D indicator make the input
nonnegative. The actual lower comparison therefore transfers to the real
functional through its proved real/lower equality, with the original
epsilon factor and without assuming source L1 or observable alignment.

No divergent totalized integral is used, no boundary convention is newly
selected and no physical event is substituted. This is regular-only and
requires source fullness, deriving target fullness. It does not prove
unrestricted Delta, arbitrary fixed-end P8.13 or physical P7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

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
    (deletion : ODeletion source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) {epsilon : ℝ} (positive : 0 < epsilon)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (hQ : Integrable (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)))
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon)) :
    sourceSchedule.definition73FullRegularAssociatedIntegral hfull
        deletion.sourceWellFormed.linePathWellFormed sourcePresentations epsilon
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor)) ≤
      targetSchedule.definition73FullRegularAssociatedIntegral (deletion.target_isFull hfull)
        deletion.targetWellFormed.linePathWellFormed targetPresentations epsilon
        (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input (deletion.target_isFull hfull)
            (by simpa only [← deletion.bounds_eq] using lowest)
            (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
            (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor))) := by
  let targetLowest : 1 ≤ target.layers.bounds.ellLo :=
    by simpa only [← deletion.bounds_eq] using lowest
  let targetFactor := deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor
  have sourceL1 := deletion.integrable_definition73RealTimeZeroExtension_literalEquation78_of_target
    hfull lowest labels tau fA epsilon factor sourceSchedule targetSchedule
    sourcePresentations targetPresentations hQ
  have sourcePositive := literalInput_nonnegative deletion.sourceWellFormed
    hfull lowest labels tau fA factor positive
  have targetPositive := literalInput_nonnegative deletion.targetWellFormed
    (deletion.target_isFull hfull) targetLowest
    (deletion.definition73TransportNormalizedLineLabeling labels) tau fA targetFactor positive
  have bound := deletion.definition73FullRegularAssociatedLIntegral_literalEquation78_le
    hfull lowest labels tau fA epsilon factor sourceSchedule targetSchedule
    sourcePresentations targetPresentations
  rw [← sourceSchedule.ofReal_definition73FullRegularAssociatedIntegral hfull
      deletion.sourceWellFormed.linePathWellFormed sourcePresentations positive
      sourceL1 (Filter.Eventually.of_forall sourcePositive),
    ← targetSchedule.ofReal_definition73FullRegularAssociatedIntegral (deletion.target_isFull hfull)
      deletion.targetWellFormed.linePathWellFormed targetPresentations positive
      hQ (Filter.Eventually.of_forall targetPositive)] at bound
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp bound
  exact mul_nonneg (le_of_lt (zpow_pos positive _)) (integral_nonneg targetPositive)

end

end Boltzmann.Molecule.ODeletion
