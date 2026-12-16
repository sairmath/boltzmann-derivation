module

public import Boltzmann.Estimates.Prop1217ActualBackwardNativeFixedPoint
public import Boltzmann.Molecule.ActualSingleAtomComponentTopShape
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# A genuine singleton terminal is determined by its actual outgoing pair

Every actual terminal is the canonical complete component of its literal
leaf. With one atom, the existing geometry exhausts all its top ends by
the two ordered top slots. The real backward-state kernel has unit Dirac
mass at every genuine contact state. Equal outgoing pairs therefore imply
equal complete native states, including all edge phases and signed clocks.
This holds for both C and O; no empty spectator is discarded by assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualSingleAtomComponentTopShape RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_top_shape
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (_one : (terminalData tree terminal).incidence.atomCount = 1)
      (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (edge : (terminalData tree terminal).incidence.Edge),
      (terminalData tree terminal).incidence.IsTopEnd edge ↔
        edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
  induction tree with
  | leaf data wf =>
      intro terminal one atom p edge
      exact canonical_singleton_top_shape data wf terminal one atom p edge
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal one atom p edge
      cases terminal with
      | inl terminal => exact ihFree terminal one atom p edge
      | inr terminal => exact ihFixed terminal one atom p edge

/-- In a COMPLETE actual one-atom terminal, its ordered outgoing pair
determines the complete genuine regular state. No top-shape premise is
added, and both C and O use the same actual backward-kernel fixed point. -/
theorem q1217_actual_terminal_singleton_output_unique
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (d : ℕ) (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (first second : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (firstContact : ∀ atom, first ∈ (p atom).definition73RegularContactStateSet epsilon)
    (secondContact : ∀ atom, second ∈ (p atom).definition73RegularContactStateSet epsilon)
    (atom : (terminalData tree terminal).incidence.Atom)
    (pair : (p atom).outgoingPhasePair first.1 = (p atom).outgoingPhasePair second.1) :
    first = second := by
  let path := (terminalWellFormed tree terminal).linePathWellFormed
  let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
  have sameTop : (fun line => first.1 (path.lineEnds.topEndOf line).1) =
      (fun line => second.1 (path.lineEnds.topEndOf line).1) := by
    funext line
    rcases (terminal_top_shape tree terminal one atom (p atom)
      (path.lineEnds.topEndOf line).1).mp (path.lineEnds.topEndOf line).2 with edge | edge
    · rw [edge]
      exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) pair
    · rw [edge]
      exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) pair
  have left := q1217_actual_backward_state_fixed_point schedule path p he first firstContact
  have right := q1217_actual_backward_state_fixed_point schedule path p he second secondContact
  rw [sameTop] at left
  exact injective_dirac (left.symm.trans right)

end

end Boltzmann.HardSphere
