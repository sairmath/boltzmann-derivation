module

public import Boltzmann.Molecule.ActualNestedParameterizedStates
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# Read the same original state through the actual fixed continuation

The existing anchored cut reader identifies the fixed output's full state.
Restricting that state recovers the SAME dependent boundary and star/time
input. Every terminal in the fixed continuation therefore reads the same
state, as required by the recursive Section 14 good-33A support transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalWitnessReadback
open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOutputVolume MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseVolume
noncomputable section

/-- The fixed continuation's terminal state is the exact composite reader
of the original full state, at its actual inherited dependent boundary. -/
theorem terminal_state_fixed_read
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf A true)
      (generalCutOutputData_wellFormed data wf A true))
    (fixed : CutTree (generalCutOutputData data wf A false)
      (generalCutOutputData_wellFormed data wf A false))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent fixed) :
    let F := generalCutOutputData data wf A false
    let read := generalCutOutputState data wf A false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A state)
    terminalState (.cut A free fixed) d (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2) (Sum.inr terminal) =
      terminalState fixed d (definition73RestrictFixedPhase d F.incidence read.1)
        (definition73RestrictStarPhase d F.incidence read.1, read.2) terminal := by
  intro F read
  let boundary := definition73RestrictFixedPhase d data.incidence state.1
  let input : Definition73RealAssociatedVariables d data.incidence :=
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  let child := (generalCutOutputRealAssociatedMeasurableEquiv data wf A d input).2
  let inherited := generalCutOutputFixedParameters data wf A d false
    (generalCutAnchoredParameters data wf A d boundary
      (generalCutOutputRealAssociatedMeasurableEquiv data wf A d input).1)
  have glue : definition73GlueFixedPhase d data.incidence boundary input.1 = state.1 :=
    congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence boundary).apply_symm_apply
        ⟨state.1, fun _ => rfl⟩)
  have readState : read = (definition73GlueFixedPhase d F.incidence inherited child.1, child.2) := by
    have original := generalCutAnchoredOutputState_eq_phaseReader data wf A d boundary input false
    simp only [generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original] at original
    change generalCutOutputState data wf A false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic A
        (definition73GlueFixedPhase d data.incidence boundary input.1, input.2)) =
          (definition73GlueFixedPhase d F.incidence inherited child.1, child.2) at original
    rw [glue] at original
    exact original
  have fixedRead : definition73RestrictFixedPhase d F.incidence read.1 = inherited := by
    rw [readState]
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d F.incidence inherited child.1 edge
  have starRead : definition73RestrictStarPhase d F.incidence read.1 = child.1 := by
    rw [readState]
    funext edge
    exact definition73GlueFixedPhase_apply_star d F.incidence inherited child.1 edge
  have timeRead : read.2 = child.2 := congrArg Prod.snd readState
  have inputRead : (definition73RestrictStarPhase d F.incidence read.1, read.2) = child :=
    Prod.ext starRead timeRead
  rw [fixedRead, inputRead]
  exact terminalState_inr data wf A free fixed d boundary input terminal

end
end Boltzmann.Molecule.Section14TerminalWitnessReadback
