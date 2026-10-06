module

public import Boltzmann.Molecule.Definition73LiteralLabelFactorIntegral
public import Boltzmann.Molecule.Definition73MoleculeIsoLiteralIntegral

/-!
# Carrier isomorphism with independently chosen target data

Equations (3.9), (7.5)--(7.8). Actual carrier transport and proved AE
choice independence remove target label/factor alignment premises. These are
regular-only all-bottom functionals, not unrestricted Delta or physical acceptance.

Locked source: arXiv:2408.07818v3. See docs/INITIAL_FACTOR_CHOICE_C537.md
for the exact premises, source mapping, frozen inventory and verification record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Classical MeasureTheory
open scoped ENNReal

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
  (targetLabels : NormalizedLineLabeling target.incidence)
  (second : AdmissibleInitialLinkFactor (d := d) (iso.wellFormed wellFormed)
    targetLabels epsilon)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)

local notation "TargetLowest" => isoLowest iso lowest
local notation "TargetFull" => iso.isFull_iff.mpr full
local notation "MappedLabels" => iso.definition73TransportNormalizedLineLabeling labels
local notation "MappedFactor" => iso.definition73TransportAdmissibleInitialLinkFactor wellFormed labels epsilon first
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA first)
local notation "TargetInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second)
local notation "MappedInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest MappedLabels tau fA MappedFactor)
local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed wellFormed) sourcePresentations epsilon
local notation "TargetMeasure" => targetSchedule.definition73FullRegularAssociatedMeasure TargetFull
  (MoleculeData.WellFormed.linePathWellFormed (iso.wellFormed wellFormed)) targetPresentations epsilon

/-- Exact original literal-Q L1 transport for an INDEPENDENTLY chosen
target labeling and admissible factor. Actual ordinary-volume AE factor uniqueness
discharges compatibility; no arbitrary singular AE transfer is assumed. -/
theorem integrable_definition73LiteralInput_arbitraryFactor_iff
    (positive : 0 < epsilon) :
    Integrable SourceInput SourceMeasure ↔ Integrable TargetInput TargetMeasure := by
  exact (iso.integrable_definition73RealTimeZeroExtension_literalEquation78_iff
    wellFormed lowest labels tau fA epsilon first sourcePresentations targetPresentations
    full sourceSchedule targetSchedule).trans
      (targetSchedule.integrable_definition73LiteralEquation78Input_label_factor_iff
        TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive targetPresentations)

/-- The genuine regular lower functional is representation independent
for ANY admissible target factor, without equality at boundary points
being postulated or infinite lower values being discarded. -/
theorem definition73FullRegularAssociatedLIntegral_arbitraryFactor_eq
    (positive : 0 < epsilon) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full
        wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (SourceInput input)) =
      targetSchedule.definition73FullRegularAssociatedLIntegral TargetFull
        (iso.wellFormed wellFormed).linePathWellFormed targetPresentations epsilon
        (fun input => ENNReal.ofReal (TargetInput input)) := by
  exact (iso.definition73FullRegularAssociatedLIntegral_literalEquation78_eq
    wellFormed lowest labels tau fA epsilon first sourcePresentations targetPresentations
    full sourceSchedule targetSchedule).trans
      (targetSchedule.definition73FullRegularAssociatedLIntegral_label_factor_eq
        TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive targetPresentations)

/-- For positive diameter, actual real literal integrals agree for ANY
independent target labeling and admissible factor. Original source L1 supplies both
the constructed-factor and chosen-factor target integrability. -/
theorem definition73FullRegularAssociatedIntegral_arbitraryFactor_eq
    (positive : 0 < epsilon) (sourceL1 : Integrable SourceInput SourceMeasure) :
    sourceSchedule.definition73FullRegularAssociatedIntegral full
        wellFormed.linePathWellFormed sourcePresentations epsilon SourceInput =
      targetSchedule.definition73FullRegularAssociatedIntegral TargetFull
        (iso.wellFormed wellFormed).linePathWellFormed targetPresentations epsilon TargetInput := by
  have mappedL1 : Integrable MappedInput TargetMeasure :=
    (iso.integrable_definition73RealTimeZeroExtension_literalEquation78_iff
      wellFormed lowest labels tau fA epsilon first sourcePresentations targetPresentations
      full sourceSchedule targetSchedule).mp sourceL1
  exact (iso.definition73FullRegularAssociatedIntegral_literalEquation78_eq
    wellFormed lowest labels tau fA epsilon first sourcePresentations targetPresentations
    full sourceSchedule targetSchedule sourceL1).trans
      (targetSchedule.definition73FullRegularAssociatedIntegral_label_factor_eq
        TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive
        targetPresentations mappedL1)

end

end Boltzmann.Molecule.MoleculeDataIso
