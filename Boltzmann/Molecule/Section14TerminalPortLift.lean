module

public import Boltzmann.Molecule.Section14TerminalWitnessReadback
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts

/-!
# Lift the paper's original near-position ports to their actual terminal

The existing literal originalPort decoder retains every port at its atom.
Complete-component restriction and either actual cut branch supply the
inverse port at that same atom. Native seriality reflects to the original
ports, so an original nonserial near pair remains admissible. These facts
supply witnesses for the Section 14 terminal position-gain consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalWitnessReadback
open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open MoleculeData.GeneralCutComponents ComponentRestrictionConstruction
noncomputable section

private theorem component_port_lift {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (atom : target.incidence.Atom) (p : source.incidence.Port)
    (owner : source.incidence.portAtom p = (R.atomEquiv.symm atom).val) :
    ∃ q : target.incidence.Port, target.incidence.portAtom q = atom ∧
      (R.portEquiv.symm q).val = p := by
  let retained := portAtRetainedAtom components (R.atomEquiv.symm atom) p owner
  refine ⟨R.portEquiv retained, ?_, congrArg Subtype.val (R.portEquiv.symm_apply_apply _)⟩
  rw [R.portAtom_map]
  have same : retained.atom = R.atomEquiv.symm atom := Subtype.ext owner
  rw [same, Equiv.apply_symm_apply]

private theorem component_serial_reflect {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components)
    (p q : target.incidence.Port) (serial : target.incidence.SerialPortsAt p q) :
    source.incidence.SerialPortsAt (R.portEquiv.symm p).val (R.portEquiv.symm q).val := by
  have atom (r : target.incidence.Port) : target.incidence.portAtom r =
      R.atomEquiv (R.portEquiv.symm r).atom := by
    simpa only [Equiv.apply_symm_apply] using R.portAtom_map (R.portEquiv.symm r)
  have edge (r : target.incidence.Port) : target.incidence.portEdge r =
      R.edgeEquiv (R.portEquiv.symm r).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm r)
  have side (r : target.incidence.Port) : target.incidence.portSide r =
      source.incidence.portSide (R.portEquiv.symm r).val := by
    simpa only [Equiv.apply_symm_apply] using R.portSide_map (R.portEquiv.symm r)
  refine ⟨?_, ?_, ?_⟩
  · have owners := serial.1
    rw [atom p, atom q] at owners
    exact congrArg Subtype.val (R.atomEquiv.injective owners)
  · intro equal
    exact serial.2.1 ((side p).trans (equal.trans (side q).symm))
  · have lines := serial.2.2
    rw [edge p, edge q, R.lineOfEdge_map, R.lineOfEdge_map] at lines
    exact congrArg Subtype.val (R.lineEquiv.injective lines)

/-- Every original port at a terminal's original atom has an actual port
at that same terminal atom, with exact literal originalPort readback. -/
theorem exists_terminal_port {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
      (p : data.incidence.Port),
      data.incidence.portAtom p = terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ →
      ∃ q : (terminalData tree terminal).incidence.Port,
        (terminalData tree terminal).incidence.portAtom q = atom ∧ originalPort tree terminal q = p := by
  induction tree with
  | leaf data wf =>
      intro terminal atom p owner
      exact component_port_lift (canonicalComponentRestrictionRealization wf {terminal}) atom p owner
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal atom p owner
      cases terminal with
      | inl terminal =>
          obtain ⟨q, qOwner, decoded⟩ := component_port_lift (generalCutOutputRealization data wf selection true)
            (terminalAtomSigmaEquiv free ⟨terminal, atom⟩) p owner
          obtain ⟨r, rOwner, original⟩ := ihFree terminal atom q qOwner
          refine ⟨r, rOwner, ?_⟩
          change (generalCutOutputPortEquiv data wf selection true (originalPort free terminal r)).val = p
          rw [original]
          exact decoded
      | inr terminal =>
          obtain ⟨q, qOwner, decoded⟩ := component_port_lift (generalCutOutputRealization data wf selection false)
            (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩) p owner
          obtain ⟨r, rOwner, original⟩ := ihFixed terminal atom q qOwner
          refine ⟨r, rOwner, ?_⟩
          change (generalCutOutputPortEquiv data wf selection false (originalPort fixed terminal r)).val = p
          rw [original]
          exact decoded

/-- Native seriality reflects through the SAME actual terminal decoder.
Thus the paper's original nonserial condition implies native nonseriality. -/
theorem terminal_serial_reflect {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree) (p q : (terminalData tree terminal).incidence.Port),
      (terminalData tree terminal).incidence.SerialPortsAt p q →
      data.incidence.SerialPortsAt (originalPort tree terminal p) (originalPort tree terminal q) := by
  induction tree with
  | leaf data wf =>
      intro terminal p q serial
      exact component_serial_reflect (canonicalComponentRestrictionRealization wf {terminal}) p q serial
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal p q serial
      cases terminal with
      | inl terminal =>
          exact ((RawIncidence.p1218_actual_output_literal_decoders data wf selection true).2.2.2.2
            (originalPort free terminal p) (originalPort free terminal q)).mp
              (ihFree terminal p q serial)
      | inr terminal =>
          exact ((RawIncidence.p1218_actual_output_literal_decoders data wf selection false).2.2.2.2
            (originalPort fixed terminal p) (originalPort fixed terminal q)).mp
              (ihFixed terminal p q serial)

end
end Boltzmann.Molecule.Section14TerminalWitnessReadback
