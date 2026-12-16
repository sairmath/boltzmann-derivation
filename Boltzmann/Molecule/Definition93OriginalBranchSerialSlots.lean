module

public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Boltzmann.Molecule.Cutting.AtomPorts

/-!
# Intrinsic serial relations and actual branch slots


Locked Definition7.3/8.11 and Proposition9.3(2), printed64--65/71/79.
The case distinction in the paper concerns actual particle-line seriality,
not arbitrary edge names. In a genuine branch presentation this relation
is exactly equality of the bottom and top slots. With parent fixed top0
and child fixed bottom1, the two serial flags are parentSlot=0 and
childSlot=1. In particular the fourth slot pair is not silently identified
with its reflected analytic case; no source covariance is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalBranchSerialSlots

open RawIncidence.Definition73AtomBranchPresentation

private theorem serial_of_pair {M : RawIncidence} {atom : M.Atom}
    {bottom top : M.Port} (pair : M.Definition73SerialPairAt atom bottom top) :
    M.SerialPortsAt bottom top := by
  have first := (M.mem_bottomPortsAt atom bottom).mp pair.1
  have second := (M.mem_topPortsAt atom top).mp pair.2.1
  refine ⟨first.1.trans second.1.symm, ?_, pair.2.2⟩
  rw [first.2, second.2]
  decide

/-- The intrinsic serial relation agrees exactly with equal slots in a
genuine local branch presentation of the original incidence. -/
theorem serial_iff_slot_eq
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (bottomSlot topSlot : Fin 2) :
    M.SerialPortsAt (presentation.bottomPortAtSlot bottomSlot)
      (presentation.topPortAtSlot topSlot) ↔ bottomSlot = topSlot := by
  have paired : M.Definition73SerialPairAt atom
      (presentation.bottomPortAtSlot bottomSlot)
      (presentation.topPortAtSlot bottomSlot) := by
    fin_cases bottomSlot
    · exact presentation.first_serial
    · exact presentation.second_serial
  constructor
  · intro serial
    have other : M.Definition73SerialPairAt atom
        (presentation.bottomPortAtSlot bottomSlot)
        (presentation.topPortAtSlot topSlot) :=
      ⟨presentation.bottomPortAtSlot_mem bottomSlot,
        presentation.topPortAtSlot_mem topSlot, serial.2.2⟩
    obtain ⟨partner, _exists, unique⟩ :=
      M.existsUnique_definition73TopPort_of_bottomPort hpath
        (presentation.bottomPortAtSlot_mem bottomSlot)
    exact presentation.topPortAtSlot_injective
      ((unique _ paired).trans (unique _ other).symm)
  · intro equal
    subst topSlot
    exact serial_of_pair paired

/-- After anchoring the same original parent-top and child-bottom fixed
ports, their serial relations with the common edge read the literal slots.
No reversal of parent/child, sides, clocks or source measures is performed. -/
theorem parent_child_serial_flags
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (F G : M.Atom) (presentations : M.Definition73AtomBranchPresentationFamily)
    (parentSlot childSlot : Fin 2) :
    (M.SerialPortsAt ((presentations F).topPortAtSlot 0)
      ((presentations F).bottomPortAtSlot parentSlot) ↔ parentSlot = 0) ∧
    (M.SerialPortsAt ((presentations G).topPortAtSlot childSlot)
      ((presentations G).bottomPortAtSlot 1) ↔ childSlot = 1) := by
  constructor
  · constructor
    · intro serial
      exact (serial_iff_slot_eq M hpath F (presentations F) parentSlot 0).mp
        (M.serialPortsAt_symm serial)
    · intro equal
      exact M.serialPortsAt_symm
        ((serial_iff_slot_eq M hpath F (presentations F) parentSlot 0).mpr equal)
  · constructor
    · intro serial
      exact ((serial_iff_slot_eq M hpath G (presentations G) 1 childSlot).mp
        (M.serialPortsAt_symm serial)).symm
    · intro equal
      exact M.serialPortsAt_symm
        ((serial_iff_slot_eq M hpath G (presentations G) 1 childSlot).mpr equal.symm)

end Boltzmann.Molecule.OriginalBranchSerialSlots
