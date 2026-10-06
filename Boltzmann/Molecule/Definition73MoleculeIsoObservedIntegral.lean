module

public import Boltzmann.Molecule.Definition73MoleculeIsoLiteralAE

/-!
# Observed regular literal integrals under actual carrier isomorphism

Locked source: arXiv:2408.07818v3, equations (3.9), (7.5)--(7.8) and
Remark 7.6, printed pages 32--33 and 64--67. The actual restricted bottom
marginal proves COMPLETE input AE equality under the singular regular measure.
Original carriers, clocks, whole strict D, minus shifts and epsilon factors
remain. Arbitrary observations concern actual phases/clocks, not a replacement
measure. Real equality retains source product L1 and derives target L1 first.
No physical-indicator correspondence, fixed-end cutting, unrestricted Delta
or full Proposition 7.5 is asserted. See docs/OBSERVED_LITERAL_INPUT_C538.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private theorem observedLowest {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← iso.bounds_eq] using lowest

variable {source target : MoleculeData} {d : ℕ}
  (iso : MoleculeDataIso source target) (wellFormed : source.WellFormed)
  (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
  (first : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
  (targetLabels : NormalizedLineLabeling target.incidence)
  (second : AdmissibleInitialLinkFactor (d := d) (iso.wellFormed wellFormed)
    targetLabels epsilon)
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)

local notation "TargetLowest" => observedLowest iso lowest
local notation "TargetFull" => iso.isFull_iff.mpr full
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA first)
local notation "TargetInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second)
local notation "Chart" => iso.definition73FullRealAssociatedMeasurableEquiv full d
local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed wellFormed) sourcePresentations epsilon
local notation "TargetMeasure" => targetSchedule.definition73FullRegularAssociatedMeasure TargetFull
  (MoleculeData.WellFormed.linePathWellFormed (iso.wellFormed wellFormed)) targetPresentations epsilon

/-- Observed original-Q L1 is representation independent for any actual
target observation pulled back by the genuine carrier chart. No pointwise
factor alignment,bottom-only observation or target L1 is assumed. -/
theorem integrable_definition73ObservedLiteralInput_iso_iff
    (positive : 0 < epsilon)
    (observable : Definition73RealAssociatedVariables d target.incidence → ℝ) :
    Integrable (fun input => observable (Chart input) * SourceInput input) SourceMeasure ↔
      Integrable (fun input => observable input * TargetInput input) TargetMeasure := by
  have inputsAE := iso.definition73FullLiteralInput_arbitraryFactor_iso_ae_eq
    wellFormed full lowest labels tau fA epsilon first targetLabels second
    sourceSchedule targetSchedule sourcePresentations targetPresentations positive
  have observedAE : (fun input => observable (Chart input) * SourceInput input) =ᵐ[SourceMeasure]
      (fun input => observable input * TargetInput input) ∘ Chart := by
    filter_upwards [inputsAE] with input heq
    exact congrArg (fun value => observable (Chart input) * value) heq
  have mapped := iso.definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
    (d := d) full wellFormed.linePathWellFormed sourceSchedule targetSchedule
    sourcePresentations targetPresentations epsilon
  have mapIff := integrable_map_equiv (μ := SourceMeasure) Chart
    (fun input => observable input * TargetInput input)
  rw [mapped] at mapIff
  exact (integrable_congr observedAE).trans mapIff.symm

/-- The actual regular lower functional with any nonnegative target
observation is carried through the original-variable iso. Original epsilon
normalization,whole D and possibly infinite values are retained. -/
theorem definition73FullRegularObservedLIntegral_iso_eq
    (positive : 0 < epsilon)
    (observable : Definition73RealAssociatedVariables d target.incidence → ℝ≥0∞) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full
        wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => observable (Chart input) * ENNReal.ofReal (SourceInput input)) =
      targetSchedule.definition73FullRegularAssociatedLIntegral TargetFull
        (iso.wellFormed wellFormed).linePathWellFormed targetPresentations epsilon
        (fun input => observable input * ENNReal.ofReal (TargetInput input)) := by
  have inputsAE := iso.definition73FullLiteralInput_arbitraryFactor_iso_ae_eq
    wellFormed full lowest labels tau fA epsilon first targetLabels second
    sourceSchedule targetSchedule sourcePresentations targetPresentations positive
  have mapped := iso.definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
    (d := d) full wellFormed.linePathWellFormed sourceSchedule targetSchedule
    sourcePresentations targetPresentations epsilon
  have mappedIntegral := lintegral_map_equiv (μ := SourceMeasure)
    (fun input => observable input * ENNReal.ofReal (TargetInput input)) Chart
  rw [mapped] at mappedIntegral
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [iso.incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon]
  congr 1
  apply Eq.trans _ mappedIntegral.symm
  apply lintegral_congr_ae
  filter_upwards [inputsAE] with input heq
  exact congrArg (fun value => observable (Chart input) * ENNReal.ofReal value) heq

/-- Observed source L1 derives observed target L1 BEFORE comparing the
actual real functionals under exact carrier transport. This is not a
claim of physical acceptance or a change of the underlying source measure. -/
theorem integrable_and_definition73FullRegularObservedIntegral_iso_eq
    (positive : 0 < epsilon)
    (observable : Definition73RealAssociatedVariables d target.incidence → ℝ)
    (sourceL1 : Integrable
      (fun input => observable (Chart input) * SourceInput input) SourceMeasure) :
    Integrable (fun input => observable input * TargetInput input) TargetMeasure ∧
      sourceSchedule.definition73FullRegularAssociatedIntegral full
          wellFormed.linePathWellFormed sourcePresentations epsilon
          (fun input => observable (Chart input) * SourceInput input) =
        targetSchedule.definition73FullRegularAssociatedIntegral TargetFull
          (iso.wellFormed wellFormed).linePathWellFormed targetPresentations epsilon
          (fun input => observable input * TargetInput input) := by
  refine ⟨(iso.integrable_definition73ObservedLiteralInput_iso_iff
    wellFormed full lowest labels tau fA epsilon first targetLabels second
    sourceSchedule targetSchedule sourcePresentations targetPresentations positive observable).mp
      sourceL1, ?_⟩
  have inputsAE := iso.definition73FullLiteralInput_arbitraryFactor_iso_ae_eq
    wellFormed full lowest labels tau fA epsilon first targetLabels second
    sourceSchedule targetSchedule sourcePresentations targetPresentations positive
  have mapped := iso.definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
    (d := d) full wellFormed.linePathWellFormed sourceSchedule targetSchedule
    sourcePresentations targetPresentations epsilon
  have mappedIntegral := integral_map_equiv (μ := SourceMeasure) Chart
    (fun input => observable input * TargetInput input)
  rw [mapped] at mappedIntegral
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  rw [iso.incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon]
  congr 1
  apply Eq.trans _ mappedIntegral.symm
  apply integral_congr_ae
  filter_upwards [inputsAE] with input heq
  exact congrArg (fun value => observable (Chart input) * value) heq

end

end Boltzmann.Molecule.MoleculeDataIso
