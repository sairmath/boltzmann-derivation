module

public import Boltzmann.Molecule.ActualCutClassReflection
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin

/-!
# Same original class through every actual terminal embedding

The native terminal operator needs its specified copied boundary and its
canonical sector to refer to the SAME original class. Compose the literal
one-cut coordinate reader through both actual children and the final full
component restriction. Prove its phase reading and class reflection, then
identify it with the existing terminalOriginalEdge. No unrelated reader or
new alignment hypothesis is given to the downstream consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalClassReflection

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualComponentProfileDensity ActualTerminalAllEdgeOrigin
open GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutPhaseReader

noncomputable section

/-- Read a standalone child's edge through the actual whole-cut carrier. -/
def childOriginalEdge (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    data.incidence.Edge :=
  ActualCutClassReflection.originalEdge wf.linePathWellFormed wf.parentAcyclic selection
    (generalCutOutputEdgeEquiv data wf selection side edge).val

theorem childOriginalEdge_sameClass (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    {first second : (generalCutOutputData data wf selection side).incidence.Edge}
    (same : (generalCutOutputData data wf selection side).incidence.SameMaximalOvSegment
      first second) :
    data.incidence.SameMaximalOvSegment
      (childOriginalEdge data wf selection side first)
      (childOriginalEdge data wf selection side second) :=
  ActualCutClassReflection.originalEdge_sameClass wf.linePathWellFormed wf.parentAcyclic
    selection ((generalCutOutputRealization data wf selection side).sameMaximalOvSegment_reflect
      same)

/-- Literal class-compatible recursion; no child-class bijection is needed. -/
def sourceEdge {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Edge → data.incidence.Edge :=
  match tree with
  | .leaf _ wf => fun component edge =>
      ((ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wf {component}).edgeEquiv.symm edge).val
  | .cut selection free fixed => fun terminal edge =>
      match terminal with
      | .inl terminal => childOriginalEdge _ _ selection true (sourceEdge free terminal edge)
      | .inr terminal => childOriginalEdge _ _ selection false (sourceEdge fixed terminal edge)

/-- Every actual terminal canonical class stays in its SAME original class,
including classes already affected by any ancestor cut. -/
theorem sourceEdge_sameClass {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (first second : (terminalData tree terminal).incidence.Edge),
      (terminalData tree terminal).incidence.SameMaximalOvSegment first second →
      data.incidence.SameMaximalOvSegment
        (sourceEdge tree terminal first) (sourceEdge tree terminal second) := by
  induction tree with
  | leaf data wf =>
      intro component first second same
      exact (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wf {component}).sameMaximalOvSegment_reflect same
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal first second same
      cases terminal with
      | inl terminal =>
          exact childOriginalEdge_sameClass data wf selection true
            (ihFree terminal first second same)
      | inr terminal =>
          exact childOriginalEdge_sameClass data wf selection false
            (ihFixed terminal first second same)

private theorem free_phase (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf selection true).incidence.Edge) :
    definition73GlueFixedPhase d (generalCutOutputData data wf selection true).incidence
      (generalCutFreeFixedParameters data wf selection d fixed)
      (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1.1 edge =
      definition73GlueFixedPhase d data.incidence fixed input.1
        (childOriginalEdge data wf selection true edge) := by
  have state := generalCutAnchoredOutputState_eq_phaseReader data wf selection d fixed input true
  have phases := congrArg (fun state => state.1 edge) state
  simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original,
    generalCutOutputFixedParameters_anchored_free] at phases
  rw [← phases, generalCutOutputState_phase]
  exact ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed
    wf.parentAcyclic selection
    (generalCutOutputEdgeEquiv data wf selection true edge).val d
    (definition73GlueFixedPhase d data.incidence fixed input.1)

private theorem fixed_phase (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf selection false).incidence.Edge) :
    definition73GlueFixedPhase d (generalCutOutputData data wf selection false).incidence
      (generalCutOutputFixedParameters data wf selection d false
        (generalCutAnchoredParameters data wf selection d fixed
          (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).1))
      (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d input).2.1 edge =
      definition73GlueFixedPhase d data.incidence fixed input.1
        (childOriginalEdge data wf selection false edge) := by
  have state := generalCutAnchoredOutputState_eq_phaseReader data wf selection d fixed input false
  have phases := congrArg (fun state => state.1 edge) state
  simp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput,
    generalCutWholeOutputMeasurableEquiv_original] at phases
  rw [← phases, generalCutOutputState_phase]
  exact ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed
    wf.parentAcyclic selection
    (generalCutOutputEdgeEquiv data wf selection false edge).val d
    (definition73GlueFixedPhase d data.incidence fixed input.1)

/-- The recursive coordinate reads the existing SAME terminal state for
all dimensions, fixed inputs and signed clocks, before contact restrictions. -/
theorem terminalState_phase_eq_sourceEdge {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence)
      (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge),
      (terminalState tree d fixed input terminal).1 edge =
        definition73GlueFixedPhase d data.incidence fixed input.1
          (sourceEdge tree terminal edge) := by
  induction tree with
  | leaf data wf =>
      intro fixed input component edge
      exact congrArg (fun state => state.1 edge)
        (pullback_glue data wf d fixed input component).symm
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro originalFixed input terminal edge
      cases terminal with
      | inl terminal =>
          rw [terminalState_inl, ihFree]
          exact free_phase data wf selection d originalFixed input (sourceEdge free terminal edge)
      | inr terminal =>
          rw [terminalState_inr, ihFixed]
          exact fixed_phase data wf selection d originalFixed input (sourceEdge fixed terminal edge)

/-- The established original-coordinate reader is the actual combinatorial
one; uniqueness uses independent arbitrary phase inputs, not support. -/
theorem terminalOriginalEdge_eq_sourceEdge {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) :
    terminalOriginalEdge tree terminal edge = sourceEdge tree terminal edge := by
  classical
  by_contra different
  obtain ⟨p, q, distinct⟩ := exists_pair_ne (PhasePoint 1)
  let phases : data.incidence.Edge → PhasePoint 1 :=
    fun original => if original = terminalOriginalEdge tree terminal edge then p else q
  obtain ⟨⟨star, fixed⟩, readback⟩ :=
    (definition73StarFixedPhaseMeasurableEquiv 1 data.incidence).surjective phases
  have same := (terminalState_phase_eq_original tree terminal edge 1 fixed (star, fun _ => 0)).symm.trans
    (terminalState_phase_eq_sourceEdge tree 1 fixed (star, fun _ => 0) terminal edge)
  change (definition73StarFixedPhaseMeasurableEquiv 1 data.incidence (star, fixed)) _ =
    (definition73StarFixedPhaseMeasurableEquiv 1 data.incidence (star, fixed)) _ at same
  rw [readback] at same
  have backward : sourceEdge tree terminal edge ≠ terminalOriginalEdge tree terminal edge :=
    Ne.symm different
  exact distinct (by simpa only [phases, ite_eq_left rfl, ite_eq_right backward] using same)

/-- Exact class compatibility for the ALREADY used terminal reader. This
is the consumer form needed to align canonical terminal copied anchors. -/
theorem terminalOriginalEdge_sameClass {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (first second : (terminalData tree terminal).incidence.Edge)
    (same : (terminalData tree terminal).incidence.SameMaximalOvSegment first second) :
    data.incidence.SameMaximalOvSegment
      (terminalOriginalEdge tree terminal first) (terminalOriginalEdge tree terminal second) := by
  rw [terminalOriginalEdge_eq_sourceEdge, terminalOriginalEdge_eq_sourceEdge]
  exact sourceEdge_sameClass tree terminal first second same

end

end Boltzmann.Molecule.ActualTerminalClassReflection
