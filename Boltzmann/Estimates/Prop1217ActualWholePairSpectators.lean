module

public import Boltzmann.Molecule.ActualEmptyComponentGeometry
public import Boltzmann.Molecule.Cutting.Elementary

/-!
# Literal empty spectators of the actual whole pair

The two original atoms of a whole {44} belong to the complete component
of the supplied actual bond. Every other complete component therefore
has an original empty edge. The existing canonical empty restriction
produces its unique literal edge, zero atoms and fullness. These are the
geometric inputs to the original normalized empty-box mass and joint-L1
consumer; no spectator shape or source-law conclusion is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule

private theorem pair_atom_bond_incidence
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (bond : data.incidence.Edge) (form : data.incidence.edgeForm bond = .bond) :
    ∀ atom : data.incidence.Atom, ∃ side,
      data.incidence.EdgeAtAtomOnSide atom side bond := by
  obtain ⟨first, second, _different, allAtoms, _pairBond, _firstDegree, _secondDegree⟩ := shape
  let certified : data.incidence.BondEdge := ⟨bond, form⟩
  have endpoints := wf.bondOrientation.parentVia_endpoints certified
  have different := wf.parentAcyclic.parent_ne ⟨bond, endpoints⟩
  have exhaustive : ∀ atom : data.incidence.Atom, atom = first ∨ atom = second := by
    intro atom
    have member : atom ∈ ({first, second} : Finset data.incidence.Atom) := by
      rw [← allAtoms]
      exact Finset.mem_univ atom
    simpa only [Finset.mem_insert, Finset.mem_singleton] using member
  have firstIncident : ∃ side, data.incidence.EdgeAtAtomOnSide first side bond := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · exact ⟨.bottom, by simpa only [parent] using endpoints.2.1⟩
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact ⟨.top, by simpa only [child] using endpoints.2.2⟩
      · exact False.elim (different (parent.trans child.symm))
  have secondIncident : ∃ side, data.incidence.EdgeAtAtomOnSide second side bond := by
    rcases exhaustive (wf.bondOrientation.parentAtom certified) with parent | parent
    · rcases exhaustive (wf.bondOrientation.childAtom certified) with child | child
      · exact False.elim (different (parent.trans child.symm))
      · exact ⟨.top, by simpa only [child] using endpoints.2.2⟩
    · exact ⟨.bottom, by simpa only [parent] using endpoints.2.1⟩
  intro atom
  rcases exhaustive atom with same | same
  · exact same.symm ▸ firstIncident
  · exact same.symm ▸ secondIncident

private theorem nonempty_edge_port
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (edge : M.Edge) (nonempty : M.edgeForm edge ≠ .emptyEnd) :
    ∃ p : M.Port, M.portEdge p = edge := by
  cases form : M.edgeForm edge with
  | bond =>
      exact ⟨path.bondOrientation.portOnSide ⟨edge, form⟩ .bottom,
        path.bondOrientation.portEdge_portOnSide ⟨edge, form⟩ .bottom⟩
  | nonemptyEnd status =>
      obtain ⟨p, member⟩ := Finset.card_pos.mp
        (show 0 < (M.portsOfEdge edge).card by
          rw [path.nonemptyEndArity edge status form]
          omega)
      exact ⟨p, (M.mem_portsOfEdge edge p).mp member⟩
  | emptyEnd => exact False.elim (nonempty form)

/-- Every actual complete component outside the original pair bond is
the canonical restriction of a literal original empty edge. -/
theorem q1217_actual_whole_pair_spectators_empty
    (data : MoleculeData) (wf : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (bond : data.incidence.Edge) (form : data.incidence.edgeForm bond = .bond)
    (component : data.incidence.MoleculeComponent)
    (spectator : component ≠ data.incidence.moleculeComponentOfEdge bond) :
    let target := componentRestrictionData data wf {component}
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
    ∃ (original : data.incidence.Edge) (edge : target.incidence.Edge),
      data.incidence.moleculeComponentOfEdge original = component ∧
      data.incidence.edgeForm original = .emptyEnd ∧
      (realization.edgeEquiv.symm edge).1 = original ∧
      (∀ other : target.incidence.Edge, other = edge) ∧
      target.incidence.edgeForm edge = .emptyEnd ∧
      target.incidence.atomCount = 0 ∧ target.incidence.IsFull := by
  classical
  intro target realization
  let original : data.incidence.Edge := Quotient.out component
  have owner : data.incidence.moleculeComponentOfEdge original = component :=
    Quotient.out_eq component
  have empty : data.incidence.edgeForm original = .emptyEnd := by
    by_contra nonempty
    obtain ⟨p, edgeRead⟩ := nonempty_edge_port wf.linePathWellFormed original nonempty
    obtain ⟨side, bondAt⟩ := pair_atom_bond_incidence data wf shape bond form
      (data.incidence.portAtom p)
    have originalAt : data.incidence.EdgeAtAtomOnSide
        (data.incidence.portAtom p) (data.incidence.portSide p) original :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, edgeRead⟩
    have same := (data.incidence.moleculeComponentOfEdge_eq_iff original bond).mpr
      (Relation.EqvGen.rel _ _ ⟨data.incidence.portAtom p,
        data.incidence.portSide p, side, originalAt, bondAt⟩)
    exact spectator (owner.symm.trans same)
  have geometry := ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
    data wf original empty
  dsimp only at geometry
  rw [owner] at geometry
  obtain ⟨edge, decoder, only, nativeEmpty, zero, full⟩ := geometry
  exact ⟨original, edge, owner, empty, decoder, only, nativeEmpty, zero, full⟩

end Boltzmann.HardSphere
