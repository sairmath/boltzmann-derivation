module

public import Boltzmann.Molecule.Definition73LiteralLabelFactorIntegral
public import Boltzmann.Molecule.Definition73AllODeletionLiteralRealIntegral

/-!
# Actual all-O comparison for independent terminal data

Definitions 3.11 and 8.10, equations (7.5)--(7.8), and the deletion stage
of Proposition 8.13 (printed pages 25--29 and 64--73). Original full source,
positive diameter and target L1 where required remain. Fixed-end cutting,
unrestricted Delta and physical acceptance are separate obligations.

Locked source: arXiv:2408.07818v3. See docs/INITIAL_FACTOR_CHOICE_C537.md
for the exact premises, source mapping, frozen inventory and verification record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private theorem deletionLowest {source target : MoleculeData}
    (deletion : AllODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← deletion.bounds_eq] using lowest

variable {source target : MoleculeData} {d : ℕ}
  (deletion : AllODeletion source target) (full : source.IsFull)
  (lowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
  (first : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
  (targetLabels : NormalizedLineLabeling target.incidence)
  (second : AdmissibleInitialLinkFactor (d := d) deletion.target_wellFormed
    targetLabels epsilon)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)

local notation "TargetLowest" => deletionLowest deletion lowest
local notation "TargetFull" => deletion.target_isFull full
local notation "MappedLabels" => deletion.transportNormalizedLineLabeling labels
local notation "MappedFactor" => deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon first
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA first)
local notation "TargetInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second)
local notation "MappedInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest MappedLabels tau fA MappedFactor)
local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed deletion.source_wellFormed) sourcePresentations epsilon
local notation "TargetMeasure" => targetSchedule.definition73FullRegularAssociatedMeasure TargetFull
  (MoleculeData.WellFormed.linePathWellFormed deletion.target_wellFormed) targetPresentations epsilon

/-- Target L1 for ANY admissible terminal factor supplies original source
literal-Q L1 along the ACTUAL complete deletion trace. Relational factor
AE uniqueness discharges target compatibility; no equality is assumed. -/
theorem integrable_definition73LiteralInput_of_arbitraryTargetFactor
    (positive : 0 < epsilon) (targetL1 : Integrable TargetInput TargetMeasure) :
    Integrable SourceInput SourceMeasure := by
  have mappedL1 : Integrable MappedInput TargetMeasure :=
    (targetSchedule.integrable_definition73LiteralEquation78Input_label_factor_iff
      TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive
      targetPresentations).mpr targetL1
  exact deletion.integrable_definition73RealTimeZeroExtension_literalEquation78_of_target
    full lowest labels tau fA epsilon first sourceSchedule targetSchedule
    sourcePresentations targetPresentations mappedL1

/-- Actual regular lower-integral deletion domination holds for ANY
admissible target initial-link factor. The original positive diameter and
integer normalization remain, and infinite lower values are allowed. -/
theorem definition73FullRegularAssociatedLIntegral_arbitraryTargetFactor_le
    (positive : 0 < epsilon) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full
        deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (SourceInput input)) ≤
      targetSchedule.definition73FullRegularAssociatedLIntegral TargetFull
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon
        (fun input => ENNReal.ofReal (TargetInput input)) := by
  calc
    _ ≤ targetSchedule.definition73FullRegularAssociatedLIntegral TargetFull
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon
        (fun input => ENNReal.ofReal (MappedInput input)) :=
      deletion.definition73FullRegularAssociatedLIntegral_literalEquation78_le
        full lowest labels tau fA epsilon first sourceSchedule targetSchedule
        sourcePresentations targetPresentations
    _ = _ := targetSchedule.definition73FullRegularAssociatedLIntegral_label_factor_eq
      TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive targetPresentations

/-- Actual regular REAL deletion domination with an independently chosen
terminal labeling and factor. Its original target L1 supplies the constructed-factor L1
and hence source L1 before the real comparison; no totalized divergent
integral or pointwise boundary equality substitutes for that chain. -/
theorem definition73FullRegularAssociatedIntegral_arbitraryTargetFactor_le
    (positive : 0 < epsilon) (targetL1 : Integrable TargetInput TargetMeasure) :
    sourceSchedule.definition73FullRegularAssociatedIntegral full
        deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon SourceInput ≤
      targetSchedule.definition73FullRegularAssociatedIntegral TargetFull
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon TargetInput := by
  have mappedL1 : Integrable MappedInput TargetMeasure :=
    (targetSchedule.integrable_definition73LiteralEquation78Input_label_factor_iff
      TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive
      targetPresentations).mpr targetL1
  calc
    _ ≤ targetSchedule.definition73FullRegularAssociatedIntegral TargetFull
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon MappedInput :=
      deletion.definition73FullRegularAssociatedIntegral_literalEquation78_le
        full lowest labels tau fA positive first sourceSchedule targetSchedule
        sourcePresentations targetPresentations mappedL1
    _ = _ := targetSchedule.definition73FullRegularAssociatedIntegral_label_factor_eq
      TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive
      targetPresentations mappedL1

end

end Boltzmann.Molecule.AllODeletion
