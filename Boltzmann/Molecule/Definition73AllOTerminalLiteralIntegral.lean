module

public import Boltzmann.Molecule.Definition73AllOTerminalLiteralWeight
public import Boltzmann.Molecule.Definition73LiteralRegularIntegrabilityEquivalence

/-!
# Choice independence of actual terminal regular literal integrals

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.11 and 3.22,
printed pages 25--29 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
Definition 8.10 and Proposition 8.13, printed pages 64--73.
Actual incidence/molecule isomorphisms transport complete regular-contact
states and zero-or-Dirac fibers. Proved global confluence CONSTRUCTS the
comparison of two actual complete O-deletion traces; no confluence, measure
identity, endpoint alignment or factor-compatibility premise is supplied.
Original empty/fixed ends, physical labels, real clocks, complete D, minus
shifts and E-star factors remain. This is regular-only all-bottom theory,
not unrestricted Delta, arbitrary fixed-end operators, physical acceptance
or full Proposition 7.5/8.13. Both terminal factors come from the SAME
original admissible value; independently chosen factors need a separate
original-measure almost-everywhere bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

attribute [local instance 100] Fintype.ofFinite

private theorem terminalLowest {source target : MoleculeData}
    (deletion : AllODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← deletion.bounds_eq] using lowest

variable {source firstTarget secondTarget : MoleculeData} {d : ℕ}
  (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)
  (lowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
  (factor : AdmissibleInitialLinkFactor (d := d) first.source_wellFormed labels epsilon)
  (firstPresentations : firstTarget.incidence.Definition73AtomBranchPresentationFamily)
  (secondPresentations : secondTarget.incidence.Definition73AtomBranchPresentationFamily)

local notation "FirstLowest" => terminalLowest first lowest
local notation "SecondLowest" => terminalLowest second lowest
local notation "FirstLabels" => first.transportNormalizedLineLabeling labels
local notation "SecondLabels" => second.transportNormalizedLineLabeling labels
local notation "FirstFactor" => first.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor
local notation "SecondFactor" => second.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor
local notation "FirstWeight" => definition73LiteralEquation78BottomWeight FirstLowest FirstLabels tau fA FirstFactor
local notation "SecondWeight" => definition73LiteralEquation78BottomWeight SecondLowest SecondLabels tau fA SecondFactor
local notation "FirstEvent" => definition73RegularTimeExtensionBottomSet firstPresentations epsilon
  (definition73RealAssociatedTimeDomain firstTarget.layers tau)
local notation "SecondEvent" => definition73RegularTimeExtensionBottomSet secondPresentations epsilon
  (definition73RealAssociatedTimeDomain secondTarget.layers tau)
local notation "Chart" => RawIncidenceIso.definition73BottomPhaseMeasurableEquiv
  (MoleculeDataIso.incidenceIso (definition73TerminalNormalizationIso first second)) d

/-- Event integrability of the two ACTUAL terminal weights is equivalent.
The iso, endpoint square and common original factor are all constructed. -/
theorem integrableOn_definition73TerminalLiteralBottomWeight_iff :
    IntegrableOn FirstWeight FirstEvent volume ↔
      IntegrableOn SecondWeight SecondEvent volume := by
  have measurableWeight := measurable_definition73LiteralEquation78BottomWeight
    SecondLowest SecondLabels tau fA SecondFactor
  have mapped := integrable_map_measure
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d firstTarget.incidence)).restrict FirstEvent)
    measurableWeight.aestronglyMeasurable (Chart).measurable.aemeasurable
  rw [(first.definition73TerminalNormalizationIso second).definition73RegularBottomEventVolume_map_eq
    first.target_wellFormed.linePathWellFormed firstPresentations secondPresentations epsilon tau] at mapped
  have weights : SecondWeight ∘ Chart = FirstWeight := by
    funext bottom
    exact first.definition73TerminalNormalizationIso_literalBottomWeight second
      lowest labels tau fA epsilon factor bottom
  rw [weights] at mapped
  exact mapped.symm

variable (full : source.IsFull)
  (firstSchedule : firstTarget.incidence.Definition73AtomLinearization)
  (secondSchedule : secondTarget.incidence.Definition73AtomLinearization)

local notation "FirstFull" => first.target_isFull full
local notation "SecondFull" => second.target_isFull full
local notation "FirstInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input FirstFull FirstLowest FirstLabels tau fA FirstFactor)
local notation "SecondInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input SecondFull SecondLowest SecondLabels tau fA SecondFactor)
local notation "FirstMeasure" => firstSchedule.definition73FullRegularAssociatedMeasure FirstFull
  (MoleculeData.WellFormed.linePathWellFormed first.target_wellFormed) firstPresentations epsilon
local notation "SecondMeasure" => secondSchedule.definition73FullRegularAssociatedMeasure SecondFull
  (MoleculeData.WellFormed.linePathWellFormed second.target_wellFormed) secondPresentations epsilon

/-- Actual terminal full-real literal-Q L1 is independent of the genuine
complete deletion sequence, local presentations and atom schedule. -/
theorem integrable_definition73TerminalLiteralInput_iff :
    Integrable FirstInput FirstMeasure ↔ Integrable SecondInput SecondMeasure := by
  have firstIff := firstSchedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    FirstFull FirstLowest FirstLabels tau fA FirstFactor firstPresentations
  have secondIff := secondSchedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    SecondFull SecondLowest SecondLabels tau fA SecondFactor secondPresentations
  have sameFirst : Fintype.ofFinite firstTarget.incidence.BottomEnd =
      Subtype.fintype firstTarget.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameSecond : Fintype.ofFinite secondTarget.incidence.BottomEnd =
      Subtype.fintype secondTarget.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameFirst] at firstIff
  rw [sameSecond] at secondIff
  exact firstIff.trans
    ((first.integrableOn_definition73TerminalLiteralBottomWeight_iff second lowest labels
      tau fA epsilon factor firstPresentations secondPresentations).trans secondIff.symm)

/-- The original regular lower functional of the actual normalized literal
input is independent of the complete deletion choice, even at infinity. -/
theorem definition73TerminalLiteralLIntegral_eq :
    firstSchedule.definition73FullRegularAssociatedLIntegral FirstFull
        first.target_wellFormed.linePathWellFormed firstPresentations epsilon
        (fun input => ENNReal.ofReal (FirstInput input)) =
      secondSchedule.definition73FullRegularAssociatedLIntegral SecondFull
        second.target_wellFormed.linePathWellFormed secondPresentations epsilon
        (fun input => ENNReal.ofReal (SecondInput input)) := by
  have measurableWeight : Measurable SecondWeight :=
    measurable_definition73LiteralEquation78BottomWeight SecondLowest SecondLabels tau fA SecondFactor
  have measurableNonnegative : Measurable (fun bottom => ENNReal.ofReal (SecondWeight bottom)) :=
    ENNReal.measurable_ofReal.comp measurableWeight
  rw [firstSchedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      FirstFull FirstLowest FirstLabels tau fA FirstFactor firstPresentations,
    secondSchedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      SecondFull SecondLowest SecondLabels tau fA SecondFactor secondPresentations,
    first.definition73TerminalNormalizationIso_epsilonFactor second d epsilon]
  congr 1
  have sameFirst : Fintype.ofFinite firstTarget.incidence.BottomEnd =
      Subtype.fintype firstTarget.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameSecond : Fintype.ofFinite secondTarget.incidence.BottomEnd =
      Subtype.fintype secondTarget.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameFirst, sameSecond]
  have weights : (fun bottom => ENNReal.ofReal (FirstWeight bottom)) =
      fun bottom => ENNReal.ofReal (SecondWeight (Chart bottom)) := by
    funext bottom
    exact congrArg ENNReal.ofReal
      (first.definition73TerminalNormalizationIso_literalBottomWeight second
        lowest labels tau fA epsilon factor bottom).symm
  rw [weights, ← lintegral_map measurableNonnegative (Chart).measurable,
    (first.definition73TerminalNormalizationIso second).definition73RegularBottomEventVolume_map_eq
      first.target_wellFormed.linePathWellFormed firstPresentations secondPresentations epsilon tau]

/-- Actual real terminal literal integrals agree after L1 for ONE terminal;
the other L1 is derived. Both factors are transported from the SAME source,
and no arbitrary factor-alignment or confluence premise is supplied. -/
theorem definition73TerminalLiteralIntegral_eq
    (firstL1 : Integrable FirstInput FirstMeasure) :
    firstSchedule.definition73FullRegularAssociatedIntegral FirstFull
        first.target_wellFormed.linePathWellFormed firstPresentations epsilon FirstInput =
      secondSchedule.definition73FullRegularAssociatedIntegral SecondFull
        second.target_wellFormed.linePathWellFormed secondPresentations epsilon SecondInput := by
  have secondL1 := (first.integrable_definition73TerminalLiteralInput_iff second
    lowest labels tau fA epsilon factor firstPresentations secondPresentations
    full firstSchedule secondSchedule).mp firstL1
  have measurableWeight : Measurable SecondWeight :=
    measurable_definition73LiteralEquation78BottomWeight SecondLowest SecondLabels tau fA SecondFactor
  rw [firstSchedule.definition73FullRegularAssociatedIntegral_literalEquation78
      FirstFull FirstLowest FirstLabels tau fA FirstFactor firstPresentations firstL1,
    secondSchedule.definition73FullRegularAssociatedIntegral_literalEquation78
      SecondFull SecondLowest SecondLabels tau fA SecondFactor secondPresentations secondL1,
    first.definition73TerminalNormalizationIso_epsilonFactor second d epsilon]
  congr 1
  have sameFirst : Fintype.ofFinite firstTarget.incidence.BottomEnd =
      Subtype.fintype firstTarget.incidence.IsBottomEnd := Subsingleton.elim _ _
  have sameSecond : Fintype.ofFinite secondTarget.incidence.BottomEnd =
      Subtype.fintype secondTarget.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [sameFirst, sameSecond]
  have weights : FirstWeight = fun bottom => SecondWeight (Chart bottom) := by
    funext bottom
    exact (first.definition73TerminalNormalizationIso_literalBottomWeight second
      lowest labels tau fA epsilon factor bottom).symm
  rw [weights, ← integral_map (Chart).measurable.aemeasurable measurableWeight.aestronglyMeasurable,
    (first.definition73TerminalNormalizationIso second).definition73RegularBottomEventVolume_map_eq
      first.target_wellFormed.linePathWellFormed firstPresentations secondPresentations epsilon tau]

end

end Boltzmann.Molecule.AllODeletion
