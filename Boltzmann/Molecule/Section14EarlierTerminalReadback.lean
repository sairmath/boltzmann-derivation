module

public import Boltzmann.Molecule.Section14TerminalTest

/-!
# Earlier witness variables are constant along the current Section 14 fiber

The same inverse-chart replacement used in the local test changes only
the current terminal's integrated input. Existing strict-prefix causality
keeps every earlier terminal's complete phase/time state unchanged.
Thus an earlier free-port position is an external center for the current
Three estimate, with no conditioning or new source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
noncomputable section

/-- Every strictly earlier terminal keeps its complete state when the
current terminal input is replaced in the SAME original reassembly. -/
theorem earlier_terminal_readback {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ terminal : TerminalComponent tree,
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)
    (terminal earlier : TerminalComponent tree)
    (before : terminalEquivFin tree earlier < terminalEquivFin tree terminal)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) :
    let whole := reassemble tree d fixed inputs terminal state
    terminalState tree d (definition73RestrictFixedPhase d data.incidence whole.1)
      (definition73RestrictStarPhase d data.incidence whole.1, whole.2) earlier =
      (definition73GlueFixedPhase d (terminalData tree earlier).incidence
        (terminalFixedParameters tree d fixed inputs earlier) (inputs earlier).1,
        (inputs earlier).2) := by
  let updated := Function.update inputs terminal
    (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)
  let source := (terminalMeasurableEquiv tree d).symm updated
  have unchanged (part : TerminalComponent tree)
      (prior : terminalEquivFin tree part < terminalEquivFin tree terminal) : updated part = inputs part := by
    apply Function.update_of_ne
    intro equal
    exact (lt_irrefl _ (equal ▸ prior))
  have sameFixed : terminalFixedParameters tree d fixed updated earlier =
      terminalFixedParameters tree d fixed inputs earlier := by
    apply terminalFixedParameters_eq_of_prefix
    intro part prior
    exact unchanged part (lt_trans prior before)
  have fixedRead : definition73RestrictFixedPhase d data.incidence
      (definition73GlueFixedPhase d data.incidence fixed source.1) = fixed := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d data.incidence fixed source.1 edge
  have starRead : definition73RestrictStarPhase d data.incidence
      (definition73GlueFixedPhase d data.incidence fixed source.1) = source.1 := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d data.incidence fixed source.1 edge
  change terminalState tree d
    (definition73RestrictFixedPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1))
    (definition73RestrictStarPhase d data.incidence (definition73GlueFixedPhase d data.incidence fixed source.1), source.2)
    earlier = _
  rw [fixedRead, starRead]
  change (definition73GlueFixedPhase d (terminalData tree earlier).incidence
    (terminalFixedParameters tree d fixed (terminalMeasurableEquiv tree d source) earlier)
    (terminalMeasurableEquiv tree d source earlier).1,
    (terminalMeasurableEquiv tree d source earlier).2) = _
  have chart : terminalMeasurableEquiv tree d source = updated := (terminalMeasurableEquiv tree d).apply_symm_apply updated
  rw [chart, sameFixed, unchanged earlier before]

end
end Boltzmann.Molecule.Section14TerminalTest
