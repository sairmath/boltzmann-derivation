module

public import Boltzmann.Molecule.Definition73ActualLiteralAE
public import Boltzmann.Molecule.Definition73MoleculeIsoFullRegularMeasure
public import Boltzmann.Molecule.Definition73MoleculeIsoLiteralIntegral

/-!
# Complete literal input transport through the original full-real chart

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

noncomputable section

private theorem isoLowest {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← iso.bounds_eq] using lowest

variable {source target : MoleculeData} {d : ℕ}
  (iso : MoleculeDataIso source target) (wellFormed : source.WellFormed)
  (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
  (first : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)

local notation "TargetLowest" => isoLowest iso lowest
local notation "TargetFull" => iso.isFull_iff.mpr full
local notation "MappedLabels" => iso.definition73TransportNormalizedLineLabeling labels
local notation "MappedFactor" => iso.definition73TransportAdmissibleInitialLinkFactor wellFormed labels epsilon first
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA first)
local notation "MappedInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest MappedLabels tau fA MappedFactor)
local notation "Chart" => iso.definition73FullRealAssociatedMeasurableEquiv full d

/-- Complete real-time literal inputs correspond POINTWISE under the
actual original-variable carrier chart,for the constructed factor. The
WHOLE strict D is checked in both branches. No integral identity is used. -/
theorem definition73FullLiteralInput_fullRealAssociatedMeasurableEquiv
    (input : Definition73RealAssociatedVariables d source.incidence) :
    MappedInput (Chart input) = SourceInput input := by
  let state := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input
  have decoded : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv TargetFull
      (Chart input) = iso.incidenceIso.definition73RealStateMeasurableEquiv d state := by
    exact (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      TargetFull).apply_symm_apply _
  have times : (Chart input).2 ∈ definition73RealAssociatedTimeDomain target.layers tau ↔
      input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau :=
    iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
    definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  by_cases intime : input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau
  · rw [ite_eq_left intime, ite_eq_left (times.mpr intime), decoded,
      iso.incidenceIso.definition73BottomPhaseRestriction_realStateMeasurableEquiv]
    exact iso.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
      wellFormed lowest labels tau fA epsilon first (definition73BottomEndPhaseRestriction state.1)
  · rw [ite_eq_right intime, ite_eq_right (fun ht => intime (times.mp ht))]

variable (targetLabels : NormalizedLineLabeling target.incidence)
  (second : AdmissibleInitialLinkFactor (d := d) (iso.wellFormed wellFormed)
    targetLabels epsilon)
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)

local notation "TargetInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second)
local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed wellFormed) sourcePresentations epsilon
local notation "TargetMeasure" => targetSchedule.definition73FullRegularAssociatedMeasure TargetFull
  (MoleculeData.WellFormed.linePathWellFormed (iso.wellFormed wellFormed)) targetPresentations epsilon

include targetSchedule targetPresentations in
/-- Independently chosen admissible factors and labels still give ACTUAL
source-measure AE compatibility of complete Q through the original chart.
The bridge uses the proved map of the two singular regular measures,not
an inference of termwise equality from scalar integral equality. -/
theorem definition73FullLiteralInput_arbitraryFactor_iso_ae_eq
    (positive : 0 < epsilon) :
    SourceInput =ᵐ[SourceMeasure] TargetInput ∘ Chart := by
  have targetAE := targetSchedule.definition73RealTimeZeroExtension_literalEquation78_label_factor_ae_eq
    TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive
    targetPresentations
  have mapped : (SourceMeasure).map Chart = TargetMeasure :=
    iso.definition73FullRegularAssociatedMeasure_map_fullRealAssociatedMeasurableEquiv_eq
      full wellFormed.linePathWellFormed sourceSchedule targetSchedule
      sourcePresentations targetPresentations epsilon
  rw [← mapped] at targetAE
  have pulled := ae_of_ae_map (Chart).measurable.aemeasurable targetAE
  filter_upwards [pulled] with input heq
  exact (iso.definition73FullLiteralInput_fullRealAssociatedMeasurableEquiv
    wellFormed full lowest labels tau fA epsilon first input).symm.trans heq

end

end Boltzmann.Molecule.MoleculeDataIso
