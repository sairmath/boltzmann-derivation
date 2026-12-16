module

public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.Cutting.ToyUp
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Complete components of a whole elementary C-molecule

The native component carrier is the quotient of all actual edges by
incidence at atoms.  In particular it includes port-free empty edges.
The explicit no-empty hypothesis below excludes those extra components;
it is not inferred from an elementary predicate on the whole atom set.

Each edge is first attached to its actual incident atom.  The singleton
or bonded-pair witnesses of Definition 8.11 then identify every complete
component.  The component cardinality is only a consequence of this
pointwise argument; no equivalence is chosen from an equality of counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

private theorem atom_owner_eq_of_sees (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (p : data.incidence.Port) (atom : data.incidence.Atom)
    (hsees : data.incidence.SeesAtom p atom) :
    data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts
        (data.incidence.portAtom p) =
      data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts atom := by
  let M := data.incidence
  have hown := M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    hdata.atomsHaveTwoBottomPorts (M.portAtom p) (M.portSide p) (M.portEdge p)
    ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, rfl, rfl⟩)
  rcases hsees with ⟨_, low, hlow, hchain⟩ | ⟨_, high, hhigh, hchain⟩
  · have heq := M.toy_oSerialChain_eq hC hchain
    rw [heq] at hlow
    exact hown.symm.trans
      (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        hdata.atomsHaveTwoBottomPorts atom .top (M.portEdge p) hlow)
  · have heq := M.toy_oSerialChain_eq hC hchain
    rw [← heq] at hhigh
    exact hown.symm.trans
      (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        hdata.atomsHaveTwoBottomPorts atom .bottom (M.portEdge p) hhigh)

private theorem whole_atoms_have_one_owner (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (helementary : data.incidence.PieceIsElementary Finset.univ Finset.univ) :
    ∃ atom : data.incidence.Atom, ∀ other : data.incidence.Atom,
      data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts other =
        data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts atom := by
  classical
  let M := data.incidence
  have singleton (atom : M.Atom) (hall : Finset.univ = {atom}) :
      ∀ other : M.Atom,
        M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts other =
          M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts atom := by
    intro other
    have hm : other ∈ ({atom} : Finset M.Atom) := hall ▸ Finset.mem_univ other
    exact congrArg (M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts)
      (Finset.mem_singleton.mp hm)
  have pair (first second : M.Atom) (hall : Finset.univ = {first, second})
      (hbond : M.PieceBondBetween Finset.univ Finset.univ first second) :
      ∀ other : M.Atom,
        M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts other =
          M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts first := by
    obtain ⟨p, _, hp, _, _, _, hsees, _⟩ := hbond
    have owners := atom_owner_eq_of_sees data hdata hC p second hsees
    rw [hp] at owners
    intro other
    have hm : other ∈ ({first, second} : Finset M.Atom) := hall ▸ Finset.mem_univ other
    rcases Finset.mem_insert.mp hm with rfl | hm
    · rfl
    · rw [Finset.mem_singleton.mp hm]
      exact owners.symm
  rcases helementary with htwo | hthree | hfour | hthirtyThree | hfortyFour
  · obtain ⟨atom, hall, _⟩ := htwo
    exact ⟨atom, singleton atom hall⟩
  · obtain ⟨atom, hall, _⟩ := hthree
    exact ⟨atom, singleton atom hall⟩
  · obtain ⟨atom, hall, _⟩ := hfour
    exact ⟨atom, singleton atom hall⟩
  · obtain ⟨first, second, _, hall, hbond, _⟩ := hthirtyThree
    exact ⟨first, pair first second hall hbond⟩
  · obtain ⟨first, second, _, hall, hbond, _⟩ := hfortyFour
    exact ⟨first, pair first second hall hbond⟩

/-- A well-formed C-molecule with a whole elementary atom shape and no
empty edges has equal actual complete components, and has at least one.
The no-empty condition is essential to the edge-carrier argument. -/
theorem toy_wholeElementary_moleculeComponent_unique (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (hempty : data.incidence.emptyEndEdges = ∅)
    (helementary : data.incidence.PieceIsElementary Finset.univ Finset.univ) :
    (∀ first second : data.incidence.MoleculeComponent, first = second) ∧
      Nonempty data.incidence.MoleculeComponent := by
  classical
  let M := data.incidence
  obtain ⟨atom, howners⟩ := whole_atoms_have_one_owner data hdata hC helementary
  have hedge (edge : M.Edge) :
      M.moleculeComponentOfEdge edge =
        M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts atom := by
    have hne : M.edgeForm edge ≠ .emptyEnd := by
      intro he
      have hm := (M.mem_emptyEndEdges edge).mpr he
      rw [hempty] at hm
      exact Finset.notMem_empty edge hm
    obtain ⟨port, hp⟩ :=
      (M.edge_ne_emptyEnd_iff_exists_port hdata.linePathWellFormed edge).mp hne
    have hinc : M.EdgeAtAtomOnSide (M.portAtom port) (M.portSide port) edge :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, hp⟩
    exact (M.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      hdata.atomsHaveTwoBottomPorts _ _ edge hinc).trans (howners _)
  have hcomponent (component : M.MoleculeComponent) :
      component = M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts atom := by
    refine Quotient.inductionOn component ?_
    exact hedge
  exact ⟨fun first second => (hcomponent first).trans (hcomponent second).symm,
    ⟨M.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts atom⟩⟩

/-- The full native edge-component carrier has cardinality one, deduced
from the preceding pointwise identification and actual nonempty witness. -/
theorem toy_wholeElementary_moleculeComponent_card (data : MoleculeData)
    (hdata : data.WellFormed) (hC : data.IsCMolecule)
    (hempty : data.incidence.emptyEndEdges = ∅)
    (helementary : data.incidence.PieceIsElementary Finset.univ Finset.univ) :
    Nat.card data.incidence.MoleculeComponent = 1 := by
  obtain ⟨heq, hnonempty⟩ :=
    data.toy_wholeElementary_moleculeComponent_unique hdata hC hempty helementary
  exact Nat.card_eq_one_iff_unique.mpr ⟨⟨heq⟩, hnonempty⟩

end
end Boltzmann.Molecule.MoleculeData
