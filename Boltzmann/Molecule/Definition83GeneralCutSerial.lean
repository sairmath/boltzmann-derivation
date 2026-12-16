module

public import Boltzmann.Molecule.Definition83GeneralCutRaw
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Actual local serial pairing in the general cut

Literal source ports retain their atoms, sides and preliminary original
line owners. The existing original path therefore supplies each serial
partner and its uniqueness. No new output path or seriality certificate is
assumed. Connected output lines and global parent acyclicity are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutSerial

open GeneralCutRaw

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

include hpath in
private theorem original_port_unique_at_atom_side_line
    (atom : M.Atom) (side : Side) (first second : M.Port)
    (firstAtom : M.portAtom first = atom) (secondAtom : M.portAtom second = atom)
    (firstSide : M.portSide first = side) (secondSide : M.portSide second = side)
    (owner : M.lineOfEdge (M.portEdge first) = M.lineOfEdge (M.portEdge second)) :
    first = second := by
  cases side with
  | bottom =>
      obtain ⟨upperFirst, serialFirst⟩ := hpath.exists_serialAt_portEdge
        ((M.mem_bottomPortsAt atom first).mpr ⟨firstAtom, firstSide⟩)
      obtain ⟨upperSecond, serialSecond⟩ := hpath.exists_serialAt_portEdge
        ((M.mem_bottomPortsAt atom second).mpr ⟨secondAtom, secondSide⟩)
      have edges := M.serialAt_edges_eq_of_same_atom_line hpath owner rfl serialFirst serialSecond
      exact hpath.eq_port_of_same_edge_on_side edges.1 firstSide secondSide
  | top =>
      obtain ⟨lowerFirst, serialFirst⟩ := hpath.exists_serialAt_of_top_incidence
        ((M.edgeAtAtomOnSide_iff atom .top (M.portEdge first)).mpr
          ⟨first, firstAtom, firstSide, rfl⟩)
      obtain ⟨lowerSecond, serialSecond⟩ := hpath.exists_serialAt_of_top_incidence
        ((M.edgeAtAtomOnSide_iff atom .top (M.portEdge second)).mpr
          ⟨second, secondAtom, secondSide, rfl⟩)
      have lowerOwner := serialFirst.2.2.trans (owner.trans serialSecond.2.2.symm)
      have edges := M.serialAt_edges_eq_of_same_atom_line hpath lowerOwner rfl serialFirst serialSecond
      exact hpath.eq_port_of_same_edge_on_side edges.2 firstSide secondSide

/-- Incidences at a fixed atom, side and original line have a unique new
edge because they have the same actual original source port. -/
theorem generalCutRaw_edge_unique_at_atom_side_line
    (atom : M.Atom) (side : Side)
    (first second : (generalCutRaw hpath hacyclic selection).Edge)
    (firstInc : (generalCutRaw hpath hacyclic selection).EdgeAtAtomOnSide atom side first)
    (secondInc : (generalCutRaw hpath hacyclic selection).EdgeAtAtomOnSide atom side second)
    (owner : (generalCutRaw hpath hacyclic selection).lineOfEdge first =
      (generalCutRaw hpath hacyclic selection).lineOfEdge second) : first = second := by
  obtain ⟨p, pa, ps, pe⟩ :=
    ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp firstInc
  obtain ⟨q, qa, qs, qe⟩ :=
    ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp secondInc
  have oldOwner : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q) := by
    rw [← generalCutRaw_port_oldLine hpath hacyclic selection p,
      ← generalCutRaw_port_oldLine hpath hacyclic selection q, pe, qe]
    exact owner
  have same := original_port_unique_at_atom_side_line hpath atom side p q pa qa ps qs oldOwner
  exact pe.symm.trans ((congrArg (generalCutRaw hpath hacyclic selection).portEdge same).trans qe)

/-- Every actual new bottom incidence retains its genuine original serial
partner, with the same local atom and original line owner. -/
theorem generalCutRaw_bottomSerial (atom : M.Atom)
    (edge : (generalCutRaw hpath hacyclic selection).Edge)
    (incident : (generalCutRaw hpath hacyclic selection).EdgeAtAtomOnSide atom .bottom edge) :
    ∃ upper, (generalCutRaw hpath hacyclic selection).SerialAt atom edge upper := by
  obtain ⟨p, pa, ps, pe⟩ :=
    ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp incident
  obtain ⟨oldUpper, serial⟩ := hpath.exists_serialAt_portEdge
    ((M.mem_bottomPortsAt atom p).mpr ⟨pa, ps⟩)
  obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
  refine ⟨(generalCutRaw hpath hacyclic selection).portEdge q, incident, ?_, ?_⟩
  · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨q, qa, qs, rfl⟩
  · rw [← pe, generalCutRaw_port_oldLine, generalCutRaw_port_oldLine, qe]
    exact serial.2.2

/-- Every actual new top incidence retains its genuine original serial
predecessor; no output pairing is supplied as a premise. -/
theorem generalCutRaw_topSerial (atom : M.Atom)
    (edge : (generalCutRaw hpath hacyclic selection).Edge)
    (incident : (generalCutRaw hpath hacyclic selection).EdgeAtAtomOnSide atom .top edge) :
    ∃ lower, (generalCutRaw hpath hacyclic selection).SerialAt atom lower edge := by
  obtain ⟨q, qa, qs, qe⟩ :=
    ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp incident
  obtain ⟨oldLower, serial⟩ := hpath.exists_serialAt_of_top_incidence
    ((M.edgeAtAtomOnSide_iff atom .top (M.portEdge q)).mpr ⟨q, qa, qs, rfl⟩)
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  refine ⟨(generalCutRaw hpath hacyclic selection).portEdge p, ?_, incident, ?_⟩
  · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p, pa, ps, rfl⟩
  · rw [← qe, generalCutRaw_port_oldLine, generalCutRaw_port_oldLine, pe]
    exact serial.2.2

/-- Serial pairing is unique at every original atom and preliminary line. -/
theorem generalCutRaw_serialUnique (atom : M.Atom)
    (lower upper lower' upper' : (generalCutRaw hpath hacyclic selection).Edge)
    (first : (generalCutRaw hpath hacyclic selection).SerialAt atom lower upper)
    (second : (generalCutRaw hpath hacyclic selection).SerialAt atom lower' upper')
    (owner : (generalCutRaw hpath hacyclic selection).lineOfEdge lower =
      (generalCutRaw hpath hacyclic selection).lineOfEdge lower') :
    lower = lower' ∧ upper = upper' := by
  refine ⟨generalCutRaw_edge_unique_at_atom_side_line hpath hacyclic selection atom .bottom
    lower lower' first.1 second.1 owner, ?_⟩
  apply generalCutRaw_edge_unique_at_atom_side_line hpath hacyclic selection atom .top
    upper upper' first.2.1 second.2.1
  exact first.2.2.symm.trans (owner.trans second.2.2)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutSerial
