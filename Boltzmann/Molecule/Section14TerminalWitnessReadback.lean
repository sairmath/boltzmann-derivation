module

public import Boltzmann.Molecule.ActualTerminalAtomPartition
public import Boltzmann.Molecule.ActualCutTreeRegularContact

/-!
# Literal terminal labels for the Section 14 goodness witnesses

Read the original signed clocks and incident ports through
the same actual cut tree and complete-component restrictions. These are
the labels needed to transport Definition 9.4's witnesses to the local
estimates in (14.28). No native measure identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalWitnessReadback
open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalCoordinateChart ActualCutTreeRegularContact ActualComponentCarrierPartition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open ComponentRestrictionConstruction
noncomputable section

/-- The native terminal clock is the literal original signed clock. -/
theorem terminal_clock {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) :
    ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : Definition73RealAssociatedVariables d data.incidence)
      (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
      (terminalState tree d fixed input terminal).2 atom =
        input.2 (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) := by
  induction tree with
  | leaf data wf =>
      intro fixed input terminal atom
      exact terminalMeasurableEquiv_leaf_time data wf d input terminal atom
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro boundary input terminal atom
      cases terminal with
      | inl terminal =>
          rw [terminalState_inl, ihFree,
            generalCutOutputRealAssociatedMeasurableEquiv_free_time]
          rfl
      | inr terminal =>
          rw [terminalState_inr, ihFixed,
            generalCutOutputRealAssociatedMeasurableEquiv_fixed_time]
          rfl

/-- Decode the same incident original port through actual cuts and the
final complete-component restriction, before any analytic variables. -/
def originalPort {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) : (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Port → data.incidence.Port :=
  match tree with
  | .leaf _ wf => fun terminal port =>
      ((canonicalComponentRestrictionRealization wf {terminal}).portEquiv.symm port).val
  | .cut selection free fixed => fun terminal port =>
      match terminal with
      | .inl value => (generalCutOutputPortEquiv _ _ selection true (originalPort free value port)).val
      | .inr value => (generalCutOutputPortEquiv _ _ selection false (originalPort fixed value port)).val

private theorem component_port_atom {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) (port : target.incidence.Port) :
    source.incidence.portAtom (R.portEquiv.symm port).val =
      (R.atomEquiv.symm (target.incidence.portAtom port)).val := by
  have same : target.incidence.portAtom port = R.atomEquiv (R.portEquiv.symm port).atom := by
    simpa only [Equiv.apply_symm_apply] using R.portAtom_map (R.portEquiv.symm port)
  rw [same, Equiv.symm_apply_apply]
  rfl

/-- The decoded port belongs to the SAME decoded original atom. -/
theorem originalPort_atom {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree) (port : (terminalData tree terminal).incidence.Port),
      data.incidence.portAtom (originalPort tree terminal port) =
        terminalAtomSigmaEquiv tree ⟨terminal, (terminalData tree terminal).incidence.portAtom port⟩ := by
  induction tree with
  | leaf data wf =>
      intro terminal port
      exact component_port_atom (canonicalComponentRestrictionRealization wf {terminal}) port
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal port
      cases terminal with
      | inl terminal =>
          change data.incidence.portAtom
            (generalCutOutputPortEquiv data wf selection true (originalPort free terminal port)).val = _
          have same := component_port_atom (generalCutOutputRealization data wf selection true)
            (originalPort free terminal port)
          change data.incidence.portAtom
            (generalCutOutputPortEquiv data wf selection true (originalPort free terminal port)).val =
              (generalCutOutputAtomEquiv data wf selection true
                ((generalCutOutputData data wf selection true).incidence.portAtom
                  (originalPort free terminal port))).val at same
          rw [ihFree] at same
          exact same
      | inr terminal =>
          change data.incidence.portAtom
            (generalCutOutputPortEquiv data wf selection false (originalPort fixed terminal port)).val = _
          have same := component_port_atom (generalCutOutputRealization data wf selection false)
            (originalPort fixed terminal port)
          change data.incidence.portAtom
            (generalCutOutputPortEquiv data wf selection false (originalPort fixed terminal port)).val =
              (generalCutOutputAtomEquiv data wf selection false
                ((generalCutOutputData data wf selection false).incidence.portAtom
                  (originalPort fixed terminal port))).val at same
          rw [ihFixed] at same
          exact same

end
end Boltzmann.Molecule.Section14TerminalWitnessReadback
