module

public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.Cutting.AtomPorts

/-!
# Original regular O fixed-end/bond slot exclusions



Locked arXiv:2408.07818v3, Definition8.2 and Figure12, printed68,
and Proposition9.3(1), complete printed78--79. At an original O atom,
regularity makes the serial partner of an original fixed end free.
The actual port-level serial-partner uniqueness identifies that partner
with the matching slot of the SAME original branch presentation.

Thus, with top0 fixed, a bottom bond must be slot1; with bottom0 fixed,
a top bond must be slot1. These are literal original edge/port statements,
with no cuts, altered fixed flags, extra degree/fullness/no-empty condition,
choice of physical source, or measure assertion. They discharge the illegal
serial O branches in the finite orientation reduction, not the entire
33A classification or the analytic/physical Proposition9.3 statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalRegularOBondSlots

open Classical
open RawIncidence.OvSegment.GeneralCutRegular

private theorem serial_ports_of_pair {M : RawIncidence} {atom : M.Atom}
    {lower upper : M.Port} (pair : M.Definition73SerialPairAt atom lower upper) :
    M.SerialPortsAt lower upper := by
  have lowerMem := (M.mem_bottomPortsAt atom lower).mp pair.1
  have upperMem := (M.mem_topPortsAt atom upper).mp pair.2.1
  refine ⟨lowerMem.1.trans upperMem.1.symm, ?_, pair.2.2⟩
  rw [lowerMem.2, upperMem.2]
  exact fun equal => Side.noConfusion equal

private theorem original_serial_partner_free {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) {fixed other : M.Port}
    (kind : M.atomKind (M.portAtom fixed) = .O)
    (fixedForm : M.edgeForm (M.portEdge fixed) = .nonemptyEnd .fixed)
    (serial : M.SerialPortsAt fixed other) :
    M.edgeForm (M.portEdge other) = .nonemptyEnd .free := by
  obtain ⟨partner, partnerSerial, freeForm⟩ :=
    original_fixed_port_free_partner hpath regular fixed kind fixedForm
  have same := M.serialPartner_unique hpath hacyclic serial partnerSerial
  exact same.symm ▸ freeForm

/-- An original fixed top0 at a regular O atom excludes a serial bottom
bond: the displayed bond slot is necessarily the opposite slot1. -/
theorem bottom_bond_slot_eq_one_of_top_zero_fixed
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (atom : M.Atom) (kind : M.atomKind atom = .O)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixedForm : M.edgeForm (presentation.topEdgeAtSlot 0) = .nonemptyEnd .fixed)
    (slot : Fin 2) (bondForm : M.edgeForm (presentation.bottomEdgeAtSlot slot) = .bond) :
    slot = 1 := by
  fin_cases slot
  · have topMem := (M.mem_topPortsAt atom presentation.topFirst).mp presentation.topFirst_mem
    have freeForm := original_serial_partner_free hpath hacyclic regular
      (fixed := presentation.topFirst) (other := presentation.bottomFirst)
      (by rw [topMem.1]; exact kind) fixedForm
      (M.serialPortsAt_symm (serial_ports_of_pair presentation.first_serial))
    change M.edgeForm (M.portEdge presentation.bottomFirst) = .bond at bondForm
    exact False.elim (EdgeForm.noConfusion (freeForm.symm.trans bondForm))
  · rfl

/-- An original fixed bottom0 at a regular O atom excludes a serial top
bond: the displayed bond slot is necessarily the opposite slot1. -/
theorem top_bond_slot_eq_one_of_bottom_zero_fixed
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (atom : M.Atom) (kind : M.atomKind atom = .O)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixedForm : M.edgeForm (presentation.bottomEdgeAtSlot 0) = .nonemptyEnd .fixed)
    (slot : Fin 2) (bondForm : M.edgeForm (presentation.topEdgeAtSlot slot) = .bond) :
    slot = 1 := by
  fin_cases slot
  · have bottomMem := (M.mem_bottomPortsAt atom presentation.bottomFirst).mp presentation.bottomFirst_mem
    have freeForm := original_serial_partner_free hpath hacyclic regular
      (fixed := presentation.bottomFirst) (other := presentation.topFirst)
      (by rw [bottomMem.1]; exact kind) fixedForm
      (serial_ports_of_pair presentation.first_serial)
    change M.edgeForm (M.portEdge presentation.topFirst) = .bond at bondForm
    exact False.elim (EdgeForm.noConfusion (freeForm.symm.trans bondForm))
  · rfl

end Boltzmann.Molecule.OriginalRegularOBondSlots
