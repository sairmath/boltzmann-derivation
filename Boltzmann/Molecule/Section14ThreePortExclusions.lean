module

public import Boltzmann.Molecule.Definition93OriginalBranchSerialSlots
public import Boltzmann.Molecule.Cutting.Degree

/-!
# Port witnesses satisfy the literal Three gain exclusions

Translate the paper's distinct/nonserial port witnesses to the exact edge
conditions of the native O Three position estimate. Both serial slot pairs
are excluded internally, and both edges of the fixed slot are excluded
externally. No event or admissible-port condition is weakened.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem edge_injective {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) {atom : M.Atom}
    {p q : M.Port} (ownerP : M.portAtom p = atom) (ownerQ : M.portAtom q = atom)
    (edges : M.portEdge p = M.portEdge q) : p = q :=
  M.portEdge_injOn_portsAtAtom path acyclic atom
    ((M.mem_portsAtAtom _ _).mpr ownerP) ((M.mem_portsAtAtom _ _).mpr ownerQ) edges

/-- A free port outside the fixed port's serial pair avoids both forbidden
external edges in the SAME branch presentation used by the O factory. -/
theorem section14_three_external_edge_exclusions (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (fixed port : M.Port) (owner : M.portAtom port = atom)
    (anchored : presentation.topPortAtSlot 0 = fixed ∨ presentation.bottomPortAtSlot 0 = fixed)
    (different : port ≠ fixed) (nonserial : ¬ M.SerialPortsAt port fixed) :
    M.portEdge port ≠ presentation.topEdgeAtSlot 0 ∧
      M.portEdge port ≠ presentation.bottomEdgeAtSlot 0 := by
  have topOwner := ((M.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem 0)).1
  have bottomOwner := ((M.mem_bottomPortsAt atom _).mp (presentation.bottomPortAtSlot_mem 0)).1
  have serial := (OriginalBranchSerialSlots.serial_iff_slot_eq M path atom presentation 0 0).mpr rfl
  constructor
  · intro edges
    have same := edge_injective path acyclic owner topOwner edges
    rcases anchored with top | bottom
    · exact different (same.trans top)
    · apply nonserial
      rw [← bottom, same]
      exact M.serialPortsAt_symm serial
  · intro edges
    have same := edge_injective path acyclic owner bottomOwner edges
    rcases anchored with top | bottom
    · apply nonserial
      rw [← top, same]
      exact serial
    · exact different (same.trans bottom)

/-- Two distinct nonserial end ports avoid each of the two forbidden
internal serial edge pairs in the SAME O branch presentation. -/
theorem section14_three_internal_edge_exclusions (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (p q : M.Port) (ownerP : M.portAtom p = atom) (ownerQ : M.portAtom q = atom)
    (different : p ≠ q) (nonserial : ¬ M.SerialPortsAt p q) :
    M.portEdge p ≠ M.portEdge q ∧
      ({M.portEdge p, M.portEdge q} : Finset M.Edge) ≠
        {presentation.bottomEdgeAtSlot 0, presentation.topEdgeAtSlot 0} ∧
      ({M.portEdge p, M.portEdge q} : Finset M.Edge) ≠
        {presentation.bottomEdgeAtSlot 1, presentation.topEdgeAtSlot 1} := by
  have edgeDifferent : M.portEdge p ≠ M.portEdge q :=
    fun equal => different (edge_injective path acyclic ownerP ownerQ equal)
  have avoid (slot : Fin 2) : ({M.portEdge p, M.portEdge q} : Finset M.Edge) ≠
      {presentation.bottomEdgeAtSlot slot, presentation.topEdgeAtSlot slot} := by
    intro equal
    have firstMember : M.portEdge p ∈
        ({presentation.bottomEdgeAtSlot slot, presentation.topEdgeAtSlot slot} : Finset M.Edge) :=
      equal ▸ Finset.mem_insert_self _ _
    have secondMember : M.portEdge q ∈
        ({presentation.bottomEdgeAtSlot slot, presentation.topEdgeAtSlot slot} : Finset M.Edge) :=
      equal ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have topOwner := ((M.mem_topPortsAt atom _).mp (presentation.topPortAtSlot_mem slot)).1
    have bottomOwner := ((M.mem_bottomPortsAt atom _).mp (presentation.bottomPortAtSlot_mem slot)).1
    have serial := (OriginalBranchSerialSlots.serial_iff_slot_eq M path atom presentation slot slot).mpr rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at firstMember secondMember
    rcases firstMember with pBottom | pTop <;> rcases secondMember with qBottom | qTop
    · exact edgeDifferent (pBottom.trans qBottom.symm)
    · apply nonserial
      rw [edge_injective path acyclic ownerP bottomOwner pBottom,
        edge_injective path acyclic ownerQ topOwner qTop]
      exact serial
    · apply nonserial
      rw [edge_injective path acyclic ownerP topOwner pTop,
        edge_injective path acyclic ownerQ bottomOwner qBottom]
      exact M.serialPortsAt_symm serial
    · exact edgeDifferent (pTop.trans qTop.symm)
  exact ⟨edgeDifferent, avoid 0, avoid 1⟩

end
end Boltzmann.Molecule.RawIncidence
