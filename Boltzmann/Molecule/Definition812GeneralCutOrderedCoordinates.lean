module

public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors

/-!
# Exact whole-cut integration coordinates and fixed-parameter restriction

The earlier output chart starts on original integrated coordinates. Here
it is composed with the INVERSE of the proved original-to-whole-cut chart.
The resulting source is the actual whole generalCutData. Its pointwise
readers use the actual whole-cut star edges, not pre-cut port incidence.

Every whole-cut fixed parameter, inherited or newly created, is restricted
through the genuine fixed-edge decoder. Nothing is integrated over this
parameter block. This module makes no claim that supplied parameters are
the paper's prescribed anchors, or that the pre-cut singular factors agree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutOrderedCoordinates

open Classical MeasureTheory GeneralCutData GeneralCutComponents GeneralCutOutputCarriers
open GeneralCutOutputVolume GeneralCutOutputNormalization GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutPhaseVolume
open RawIncidence.OvSegment.GeneralCutStarData

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Start on actual WHOLE-CUT integrated variables. The inverse original
chart is essential: original phase labels are not new incident-edge labels. -/
def generalCutWholeOutputMeasurableEquiv (d : ℕ) :
    Definition73RealAssociatedVariables d Whole ≃ᵐ
      (Definition73RealAssociatedVariables d Free × Definition73RealAssociatedVariables d Fixed) :=
  (generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d).symm.trans
      (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d)

/-- Native whole-cut Lebesgue volume is exactly free-output volume times
fixed-output volume, with no extra variables or normalizing constant. -/
theorem measurePreserving_generalCutWholeOutputMeasurableEquiv (d : ℕ) :
    MeasurePreserving (generalCutWholeOutputMeasurableEquiv data wellFormed selection d)
      (definition73RealAssociatedLebesgueVolume d Whole)
      ((definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed)) := by
  exact (measurePreserving_generalCutOutputRealAssociatedMeasurableEquiv
    data wellFormed selection d).comp
      (MeasurePreserving.symm
        (generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection d)
        (measurePreserving_generalCutRealAssociatedMeasurableEquiv
          wellFormed.linePathWellFormed wellFormed.parentAcyclic selection d))

private theorem inverseWhole_phase (d : ℕ)
    (input : Definition73RealAssociatedVariables d Whole) (edge : Definition73StarEdge Whole) :
    ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection d).symm input).1
        (generalCutStarEdgeEquiv wellFormed.linePathWellFormed wellFormed.parentAcyclic selection edge) =
      input.1 edge := by
  have same := congrArg (fun state : Definition73RealAssociatedVariables d Whole => state.1 edge)
    ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection d).apply_symm_apply input)
  change generalCutStarPhaseMeasurableEquiv wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d
      ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection d).symm input).1 edge = input.1 edge at same
  rwa [generalCutStarPhaseMeasurableEquiv_apply] at same

/-- The standalone star edge retains its exact constructed whole-cut edge. -/
def generalCutOutputStarEdge (side : Bool)
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection side).incidence) :
    Definition73StarEdge Whole :=
  ⟨(generalCutOutputEdgeEquiv data wellFormed selection side edge.val).val,
    (generalCutOutputEdgeEquiv_star_iff data wellFormed selection side edge.val).mp edge.property⟩

/-- The fixed-parameter decoder includes both inherited and new fixed ends. -/
def generalCutOutputFixedEdge (side : Bool)
    (edge : Definition73FixedEdge (generalCutOutputData data wellFormed selection side).incidence) :
    Definition73FixedEdge Whole :=
  ⟨(generalCutOutputEdgeEquiv data wellFormed selection side edge.val).val,
    (generalCutOutputEdgeEquiv_fixed_iff data wellFormed selection side edge.val).mp edge.property⟩

/-- The actual integrated input on either side of the exact volume chart. -/
def generalCutOutputIntegratedInput (d : ℕ) :
    (side : Bool) → Definition73RealAssociatedVariables d Whole →
      Definition73RealAssociatedVariables d (generalCutOutputData data wellFormed selection side).incidence
  | true, input => (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).1
  | false, input => (generalCutWholeOutputMeasurableEquiv data wellFormed selection d input).2

/-- Exact star-phase reader after cancelling the original-coordinate chart. -/
theorem generalCutOutputIntegratedInput_phase (d : ℕ) (side : Bool)
    (input : Definition73RealAssociatedVariables d Whole)
    (edge : Definition73StarEdge (generalCutOutputData data wellFormed selection side).incidence) :
    (generalCutOutputIntegratedInput data wellFormed selection d side input).1 edge =
      input.1 (generalCutOutputStarEdge data wellFormed selection side edge) := by
  cases side with
  | false =>
      change (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
        ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection d).symm input)).2.1 edge = _
      rw [generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase]
      exact inverseWhole_phase data wellFormed selection d input
        (generalCutOutputStarEdge data wellFormed selection false edge)
  | true =>
      change (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
        ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection d).symm input)).1.1 edge = _
      rw [generalCutOutputRealAssociatedMeasurableEquiv_free_phase]
      exact inverseWhole_phase data wellFormed selection d input
        (generalCutOutputStarEdge data wellFormed selection true edge)

/-- The same signed real atom clock survives both coordinate maps. -/
theorem generalCutOutputIntegratedInput_time (d : ℕ) (side : Bool)
    (input : Definition73RealAssociatedVariables d Whole)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    (generalCutOutputIntegratedInput data wellFormed selection d side input).2 atom =
      input.2 (generalCutOutputAtomEquiv data wellFormed selection side atom).val := by
  cases side with
  | false =>
      change (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
        ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection d).symm input)).2.2 atom = _
      rw [generalCutOutputRealAssociatedMeasurableEquiv_fixed_time]
      rfl
  | true =>
      change (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
        ((generalCutRealAssociatedMeasurableEquiv wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection d).symm input)).1.2 atom = _
      rw [generalCutOutputRealAssociatedMeasurableEquiv_free_time]
      rfl

/-- Restrict one explicit whole-cut fixed block to either actual output. -/
def generalCutOutputFixedParameters (d : ℕ) (side : Bool)
    (parameters : Definition73FixedPhaseConfiguration d Whole) :
    Definition73FixedPhaseConfiguration d (generalCutOutputData data wellFormed selection side).incidence :=
  fun edge => parameters (generalCutOutputFixedEdge data wellFormed selection side edge)

theorem measurable_generalCutOutputFixedParameters (d : ℕ) (side : Bool) :
    Measurable (generalCutOutputFixedParameters data wellFormed selection d side) := by
  apply measurable_pi_lambda
  intro edge
  exact measurable_pi_apply (generalCutOutputFixedEdge data wellFormed selection side edge)

/-- Assemble the actual standalone all-edge state from its integrated input
and the restriction of the SAME explicit whole-cut fixed parameter block. -/
def generalCutOutputParameterizedState (d : ℕ) (side : Bool)
    (parameters : Definition73FixedPhaseConfiguration d Whole)
    (input : Definition73RealAssociatedVariables d
      (generalCutOutputData data wellFormed selection side).incidence) :
    Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed selection side).incidence :=
  (definition73GlueFixedPhase d _
    (generalCutOutputFixedParameters data wellFormed selection d side parameters) input.1, input.2)

/-- The parameterized state is jointly measurable, without assigning or
integrating any fixed phase. -/
theorem measurable_generalCutOutputParameterizedState (d : ℕ) (side : Bool) :
    Measurable (fun pair : Definition73FixedPhaseConfiguration d Whole ×
        Definition73RealAssociatedVariables d (generalCutOutputData data wellFormed selection side).incidence =>
      generalCutOutputParameterizedState data wellFormed selection d side pair.1 pair.2) := by
  exact ((definition73StarFixedPhaseMeasurableEquiv d _).measurable.comp
    (measurable_snd.fst.prodMk
      ((measurable_generalCutOutputFixedParameters data wellFormed selection d side).comp measurable_fst))).prodMk
    measurable_snd.snd

/-- Genuine standalone state reconstruction: star variables and all fixed
parameters use their distinct exact carriers. No incidence-label shortcut. -/
theorem generalCutOutputState_eq_parameterized (d : ℕ) (side : Bool)
    (parameters : Definition73FixedPhaseConfiguration d Whole)
    (input : Definition73RealAssociatedVariables d Whole) :
    generalCutOutputState data wellFormed selection side
        (definition73GlueFixedPhase d Whole parameters input.1, input.2) =
      generalCutOutputParameterizedState data wellFormed selection d side parameters
        (generalCutOutputIntegratedInput data wellFormed selection d side input) := by
  apply Prod.ext
  · funext edge
    by_cases star : edge ∈ (generalCutOutputData data wellFormed selection side).incidence.starEdges
    · let integrated : Definition73StarEdge
          (generalCutOutputData data wellFormed selection side).incidence := ⟨edge, star⟩
      change _ = definition73GlueFixedPhase d _ _ _ integrated.val
      rw [definition73GlueFixedPhase_apply_star, generalCutOutputIntegratedInput_phase,
        generalCutOutputState_phase]
      exact definition73GlueFixedPhase_apply_star d Whole parameters input.1
        (generalCutOutputStarEdge data wellFormed selection side integrated)
    · let fixed : Definition73FixedEdge
          (generalCutOutputData data wellFormed selection side).incidence :=
        ⟨edge, ((generalCutOutputData data wellFormed selection side).incidence.not_mem_starEdges_iff_mem_fixedEndEdges
          edge).mp star⟩
      change _ = definition73GlueFixedPhase d _ _ _ fixed.val
      rw [definition73GlueFixedPhase_apply_fixed, generalCutOutputState_phase]
      exact definition73GlueFixedPhase_apply_fixed d Whole parameters input.1
        (generalCutOutputFixedEdge data wellFormed selection side fixed)
  · funext atom
    exact (generalCutOutputIntegratedInput_time data wellFormed selection d side input atom).symm

/-- The exact integer-power prefactors multiply to the actual whole-cut
prefactor. Nonzero is the unchanged algebraic premise, not positivity. -/
theorem generalCutWhole_output_epsilonFactor_mul (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    definition73AssociatedEpsilonFactor d Free epsilon *
      definition73AssociatedEpsilonFactor d Fixed epsilon =
        definition73AssociatedEpsilonFactor d Whole epsilon := by
  rw [generalCutOutput_associatedEpsilonFactor_mul data wellFormed selection d nonzero]
  exact (generalCut_associatedEpsilonFactor wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d epsilon).symm

end
end Boltzmann.Molecule.MoleculeData.GeneralCutOrderedCoordinates
