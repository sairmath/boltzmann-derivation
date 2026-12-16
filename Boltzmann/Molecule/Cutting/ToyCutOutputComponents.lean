module

public import Boltzmann.Molecule.Cutting.ToyCutRawArity
public import Boltzmann.Molecule.Cutting.ToyCutLineCarrier
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# The actual two sets of complete cut components

The side of a cut edge is its original copy's Boolean coordinate. This
coordinate is constant on complete molecule components because each actual
port at an atom has that atom's cut side. Selecting components by this
coordinate therefore retains exactly the requested edge copies, including
all original empty edges on the free side. No old-line equivalence is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-- Complete components containing an actual edge copy on the requested side.
`true` is the free output; `false` is the fixed output. -/
def toyCutOutputComponents (M : RawIncidence) (A : Finset M.Atom) (side : Bool) :
    Finset (M.toyCutRaw A).toyCutReline.MoleculeComponent := by
  classical
  exact (Finset.univ.filter fun edge => (M.toyCutEdgeEquiv A edge).1.2 = side).image
    (M.toyCutRaw A).toyCutReline.moleculeComponentOfEdge

private theorem port_copy_side (M : RawIncidence) (A : Finset M.Atom) (p : M.Port) :
    (M.toyCutEdgeEquiv A ((M.toyCutRaw A).toyCutReline.portEdge p)).1.2 =
      decide (M.portAtom p ∈ A) := by
  rw [show (M.toyCutRaw A).toyCutReline.portEdge p = (M.toyCutRaw A).portEdge p from rfl,
    M.toyCutRaw_portEdge_decode]
  rfl

/-- Complete-component connectivity preserves the actual cut-copy side. -/
theorem toyCutOutput_side_eq_of_sameComponent (M : RawIncidence) (A : Finset M.Atom)
    {first second : (M.toyCutRaw A).toyCutReline.Edge}
    (same : (M.toyCutRaw A).toyCutReline.SameMoleculeComponent first second) :
    (M.toyCutEdgeEquiv A first).1.2 = (M.toyCutEdgeEquiv A second).1.2 := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨atom, firstSide, secondSide, hfirst, hsecond⟩ := adjacent
      obtain ⟨p, hpAtom, _, hpEdge⟩ :=
        ((M.toyCutRaw A).toyCutReline.edgeAtAtomOnSide_iff _ _ _).mp hfirst
      obtain ⟨q, hqAtom, _, hqEdge⟩ :=
        ((M.toyCutRaw A).toyCutReline.edgeAtAtomOnSide_iff _ _ _).mp hsecond
      rw [← hpEdge, ← hqEdge, M.port_copy_side, M.port_copy_side]
      change M.portAtom p = atom at hpAtom
      change M.portAtom q = atom at hqAtom
      rw [hpAtom, hqAtom]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- The chosen complete components contain exactly the requested edge copies. -/
@[simp] theorem toyCutOutput_component_mem_iff (M : RawIncidence) (A : Finset M.Atom)
    (side : Bool) (edge : (M.toyCutRaw A).toyCutReline.Edge) :
    (M.toyCutRaw A).toyCutReline.moleculeComponentOfEdge edge ∈
      M.toyCutOutputComponents A side ↔ (M.toyCutEdgeEquiv A edge).1.2 = side := by
  classical
  constructor
  · intro h
    obtain ⟨other, hother, hsame⟩ := Finset.mem_image.mp h
    have sideSame := M.toyCutOutput_side_eq_of_sameComponent A
      (((M.toyCutRaw A).toyCutReline.moleculeComponentOfEdge_eq_iff _ _).mp hsame)
    exact sideSame.symm.trans (Finset.mem_filter.mp hother).2
  · intro h
    exact Finset.mem_image.mpr ⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- Selection of a port is exactly selection of its original atom's side. -/
@[simp] theorem toyCutOutput_port_component_mem_iff (M : RawIncidence)
    (A : Finset M.Atom) (side : Bool) (port : M.Port) :
    (M.toyCutRaw A).toyCutReline.moleculeComponentOfEdge
        ((M.toyCutRaw A).toyCutReline.portEdge port) ∈ M.toyCutOutputComponents A side ↔
      decide (M.portAtom port ∈ A) = side := by
  rw [M.toyCutOutput_component_mem_iff, M.port_copy_side]

/-- Every original atom lies in precisely its own cut side's selected components. -/
theorem toyCutOutput_atom_component_mem_iff (M : RawIncidence) (A : Finset M.Atom)
    (hbottom : M.AtomsHaveTwoBottomPorts) (side : Bool) (atom : M.Atom) :
    (∃ edge atomSide,
      (M.toyCutRaw A).toyCutReline.moleculeComponentOfEdge edge ∈
        M.toyCutOutputComponents A side ∧
      (M.toyCutRaw A).toyCutReline.EdgeAtAtomOnSide atom atomSide edge) ↔
      decide (atom ∈ A) = side := by
  classical
  constructor
  · rintro ⟨edge, atomSide, selected, incident⟩
    obtain ⟨port, hpAtom, _, hpEdge⟩ :=
      ((M.toyCutRaw A).toyCutReline.edgeAtAtomOnSide_iff _ _ _).mp incident
    rw [← hpEdge, M.toyCutOutput_port_component_mem_iff] at selected
    change M.portAtom port = atom at hpAtom
    rwa [hpAtom] at selected
  · intro h
    have hnonempty : (M.bottomPortsAt atom).Nonempty :=
      Finset.card_pos.mp (by rw [hbottom atom]; omega)
    obtain ⟨port, hp⟩ := hnonempty
    have hpAtom := (M.mem_bottomPortsAt atom port).mp hp
    refine ⟨(M.toyCutRaw A).toyCutReline.portEdge port, .bottom, ?_, ?_⟩
    · rw [M.toyCutOutput_port_component_mem_iff, hpAtom.1]
      exact h
    · rw [(M.toyCutRaw A).toyCutReline.edgeAtAtomOnSide_iff]
      exact ⟨port, hpAtom.1, hpAtom.2, rfl⟩

end

end Boltzmann.Molecule.RawIncidence
