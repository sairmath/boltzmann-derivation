module

public import Boltzmann.Molecule.Definition73MoleculeIsoLiteralBottomWeight
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor
public import Boltzmann.Molecule.Definition73LiteralRegularIntegrabilityEquivalence

/-!
# Representation independence of the actual literal regular integral

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.7 and 3.22,
printed pages 25--27 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
printed pages 64--67. These are explicit bridges for the existing carriers,
not a replacement definition or a termwise inference from total mass.
Actual physical labels, initial-link boundary choices, signed atom clocks,
whole strict D, original minus shifts and the E-star normalization remain.
The associated-integral conclusions are regular-only and integrate all
bottom ends. No unrestricted Delta, physical-prescription or full
Proposition 7.5 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

attribute [local instance 100] Fintype.ofFinite

private theorem transportedLowest {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← iso.bounds_eq] using lowest

variable {source target : MoleculeData} {d : ℕ}
  (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
  (lowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
  (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)

local notation "TargetLowest" => transportedLowest iso lowest
local notation "TargetLabels" => iso.definition73TransportNormalizedLineLabeling labels
local notation "TargetFactor" => iso.definition73TransportAdmissibleInitialLinkFactor hWF labels epsilon factor
local notation "SourceWeight" => definition73LiteralEquation78BottomWeight lowest labels tau fA factor
local notation "TargetWeight" => definition73LiteralEquation78BottomWeight TargetLowest TargetLabels tau fA TargetFactor
local notation "SourceEvent" => definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
  (definition73RealAssociatedTimeDomain source.layers tau)
local notation "TargetEvent" => definition73RegularTimeExtensionBottomSet targetPresentations epsilon
  (definition73RealAssociatedTimeDomain target.layers tau)
local notation "Chart" => iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d

/-- Literal event integrability is equivalent under exact molecule
renaming, using the actual constructed target factor and complete weight. -/
theorem integrableOn_definition73LiteralEquation78BottomWeight_iff :
    IntegrableOn SourceWeight SourceEvent volume ↔
      IntegrableOn TargetWeight TargetEvent volume := by
  have measurableWeight := measurable_definition73LiteralEquation78BottomWeight
    TargetLowest TargetLabels tau fA TargetFactor
  have mapped := integrable_map_measure
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)).restrict SourceEvent)
    measurableWeight.aestronglyMeasurable (Chart).measurable.aemeasurable
  rw [iso.definition73RegularBottomEventVolume_map_eq hWF.linePathWellFormed
    sourcePresentations targetPresentations epsilon tau] at mapped
  have weights : TargetWeight ∘ Chart = SourceWeight := by
    funext bottom
    exact iso.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
      hWF lowest labels tau fA epsilon factor bottom
  rw [weights] at mapped
  exact mapped.symm

variable (full : source.IsFull)
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)

local notation "TargetFull" => iso.isFull_iff.mpr full
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA factor)
local notation "TargetInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest TargetLabels tau fA TargetFactor)
local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  hWF.linePathWellFormed sourcePresentations epsilon
local notation "TargetMeasure" => targetSchedule.definition73FullRegularAssociatedMeasure TargetFull
  (MoleculeData.WellFormed.linePathWellFormed (iso.wellFormed hWF)) targetPresentations epsilon

/-- Actual original-carrier literal-Q L1 is equivalent, independently of
the two schedules and local branch choices. Target fullness is derived. -/
theorem integrable_definition73RealTimeZeroExtension_literalEquation78_iff :
    Integrable SourceInput SourceMeasure ↔ Integrable TargetInput TargetMeasure := by
  have sourceIff := sourceSchedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    full lowest labels tau fA factor sourcePresentations
  have targetIff := targetSchedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    TargetFull TargetLowest TargetLabels tau fA TargetFactor targetPresentations
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource] at sourceIff
  rw [sameTarget] at targetIff
  exact sourceIff.trans
    ((iso.integrableOn_definition73LiteralEquation78BottomWeight_iff hWF lowest labels
      tau fA epsilon factor sourcePresentations targetPresentations).trans targetIff.symm)

/-- Exact equality of the actual regular lower functional for the literal
input. Infinite values, original integer epsilon factor and whole D remain. -/
theorem definition73FullRegularAssociatedLIntegral_literalEquation78_eq :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full
        hWF.linePathWellFormed sourcePresentations epsilon
        (fun input => ENNReal.ofReal (SourceInput input)) =
      targetSchedule.definition73FullRegularAssociatedLIntegral TargetFull
        (iso.wellFormed hWF).linePathWellFormed targetPresentations epsilon
        (fun input => ENNReal.ofReal (TargetInput input)) := by
  have measurableWeight : Measurable TargetWeight :=
    measurable_definition73LiteralEquation78BottomWeight TargetLowest TargetLabels tau fA TargetFactor
  have measurableNonnegative : Measurable (fun bottom => ENNReal.ofReal (TargetWeight bottom)) :=
    ENNReal.measurable_ofReal.comp measurableWeight
  rw [sourceSchedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      full lowest labels tau fA factor sourcePresentations,
    targetSchedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      TargetFull TargetLowest TargetLabels tau fA TargetFactor targetPresentations,
    iso.incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon]
  congr 1
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  have weights : (fun bottom => ENNReal.ofReal (SourceWeight bottom)) =
      fun bottom => ENNReal.ofReal (TargetWeight (Chart bottom)) := by
    funext bottom
    exact congrArg ENNReal.ofReal
      (iso.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
        hWF lowest labels tau fA epsilon factor bottom).symm
  rw [weights, ← lintegral_map measurableNonnegative (Chart).measurable,
    iso.definition73RegularBottomEventVolume_map_eq hWF.linePathWellFormed
      sourcePresentations targetPresentations epsilon tau]

/-- The real literal integral is representation independent after ORIGINAL
source L1; target L1 is proved by the exact carrier equivalence above.
No positivity or replacement initial-link boundary convention is required. -/
theorem definition73FullRegularAssociatedIntegral_literalEquation78_eq
    (sourceL1 : Integrable SourceInput SourceMeasure) :
    sourceSchedule.definition73FullRegularAssociatedIntegral full
        hWF.linePathWellFormed sourcePresentations epsilon SourceInput =
      targetSchedule.definition73FullRegularAssociatedIntegral TargetFull
        (iso.wellFormed hWF).linePathWellFormed targetPresentations epsilon TargetInput := by
  have targetL1 := (iso.integrable_definition73RealTimeZeroExtension_literalEquation78_iff
    hWF lowest labels tau fA epsilon factor sourcePresentations targetPresentations
    full sourceSchedule targetSchedule).mp sourceL1
  have measurableWeight : Measurable TargetWeight :=
    measurable_definition73LiteralEquation78BottomWeight TargetLowest TargetLabels tau fA TargetFactor
  rw [sourceSchedule.definition73FullRegularAssociatedIntegral_literalEquation78
      full lowest labels tau fA factor sourcePresentations sourceL1,
    targetSchedule.definition73FullRegularAssociatedIntegral_literalEquation78
      TargetFull TargetLowest TargetLabels tau fA TargetFactor targetPresentations targetL1,
    iso.incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon]
  congr 1
  have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
      Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
      Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameSource, sameTarget]
  have weights : SourceWeight = fun bottom => TargetWeight (Chart bottom) := by
    funext bottom
    exact (iso.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
      hWF lowest labels tau fA epsilon factor bottom).symm
  rw [weights, ← integral_map (Chart).measurable.aemeasurable measurableWeight.aestronglyMeasurable,
    iso.definition73RegularBottomEventVolume_map_eq hWF.linePathWellFormed
      sourcePresentations targetPresentations epsilon tau]

end

end Boltzmann.Molecule.MoleculeDataIso
