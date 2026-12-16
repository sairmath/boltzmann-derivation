module

public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.Cutting.OvOrder
public import Boltzmann.Molecule.Recollision
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Whole atom components and complete molecule components

For a well-formed actual molecule without empty edges, the whole atom-bond
quotient and the complete edge-incidence quotient are equivalent. The forward
map is the existing canonical owner of an atom. The inverse attaches every
actual edge to an actual incident port and then to that port's atom. Edge
arity and orientation show that this choice is independent of the port;
shared-atom adjacency then makes it descend to complete components.

The no-empty condition excludes precisely the port-free edge components.
No C-only, connectedness, or cutting hypothesis is needed. Cardinality is a
consequence of the explicit carrier equivalence, never its construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem atom_owner_eq_of_parent (data : MoleculeData)
    (hdata : data.WellFormed) {a b : data.incidence.Atom}
    (hab : data.incidence.Parent a b) :
    data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts a =
      data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts b := by
  obtain ⟨edge, _, ha, hb⟩ := hab
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    hdata.atomsHaveTwoBottomPorts a .bottom edge ha).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        hdata.atomsHaveTwoBottomPorts b .top edge hb)

private theorem atom_owner_eq_of_same_bond_component (data : MoleculeData)
    (hdata : data.WellFormed)
    {a b : data.incidence.AtomIn Finset.univ}
    (hab : data.incidence.SameBondComponentWithin Finset.univ a b) :
    data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts a.1 =
      data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts b.1 := by
  induction hab with
  | rel a b hab =>
      rcases hab with hab | hba
      · exact atom_owner_eq_of_parent data hdata hab
      · exact (atom_owner_eq_of_parent data hdata hba).symm
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def wholeAtomComponentOwner (data : MoleculeData) (hdata : data.WellFormed) :
    data.incidence.BondComponent Finset.univ → data.incidence.MoleculeComponent :=
  Quotient.lift
    (fun a => data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts a.1)
    (fun _ _ hab => atom_owner_eq_of_same_bond_component data hdata hab)

private theorem atom_component_eq_of_incident_same_edge (data : MoleculeData)
    (hdata : data.WellFormed) {edge : data.incidence.Edge}
    {a b : data.incidence.Atom} {sa sb : Side}
    (ha : data.incidence.EdgeAtAtomOnSide a sa edge)
    (hb : data.incidence.EdgeAtAtomOnSide b sb edge) :
    data.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩ =
      data.incidence.atomBondComponent Finset.univ ⟨b, Finset.mem_univ b⟩ := by
  apply Quotient.sound
  cases sa <;> cases sb
  · have heq := hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide ha hb
    subst b
    exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (Or.inl
      ⟨edge, data.incidence.parentVia_of_edgeAtAtomOnSide hdata.linePathWellFormed ha hb⟩)
  · exact Relation.EqvGen.rel _ _ (Or.inr
      ⟨edge, data.incidence.parentVia_of_edgeAtAtomOnSide hdata.linePathWellFormed hb ha⟩)
  · have heq := hdata.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide ha hb
    subst b
    exact Relation.EqvGen.refl _

private theorem whole_edge_has_port (data : MoleculeData) (hdata : data.WellFormed)
    (hempty : data.incidence.emptyEndEdges = ∅) (edge : data.incidence.Edge) :
    ∃ port : data.incidence.Port, data.incidence.portEdge port = edge := by
  apply (data.incidence.edge_ne_emptyEnd_iff_exists_port hdata.linePathWellFormed edge).mp
  intro he
  have hm := (data.incidence.mem_emptyEndEdges edge).mpr he
  rw [hempty] at hm
  exact Finset.notMem_empty edge hm

private def wholeEdgePort (data : MoleculeData) (hdata : data.WellFormed)
    (hempty : data.incidence.emptyEndEdges = ∅) (edge : data.incidence.Edge) :
    data.incidence.Port :=
  Classical.choose (whole_edge_has_port data hdata hempty edge)

private theorem wholeEdgePort_incidence (data : MoleculeData) (hdata : data.WellFormed)
    (hempty : data.incidence.emptyEndEdges = ∅) (edge : data.incidence.Edge) :
    data.incidence.EdgeAtAtomOnSide
      (data.incidence.portAtom (wholeEdgePort data hdata hempty edge))
      (data.incidence.portSide (wholeEdgePort data hdata hempty edge)) edge := by
  exact (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
    ⟨wholeEdgePort data hdata hempty edge, rfl, rfl,
      Classical.choose_spec (whole_edge_has_port data hdata hempty edge)⟩

private theorem edge_atom_component_eq_of_same_component (data : MoleculeData)
    (hdata : data.WellFormed) (hempty : data.incidence.emptyEndEdges = ∅)
    {first second : data.incidence.Edge}
    (hsame : data.incidence.SameMoleculeComponent first second) :
    data.incidence.atomBondComponent Finset.univ
        ⟨data.incidence.portAtom (wholeEdgePort data hdata hempty first), Finset.mem_univ _⟩ =
      data.incidence.atomBondComponent Finset.univ
        ⟨data.incidence.portAtom (wholeEdgePort data hdata hempty second), Finset.mem_univ _⟩ := by
  induction hsame with
  | rel first second hrel =>
      obtain ⟨a, sa, sb, ha, hb⟩ := hrel
      exact (atom_component_eq_of_incident_same_edge data hdata
        (wholeEdgePort_incidence data hdata hempty first) ha).trans
          (atom_component_eq_of_incident_same_edge data hdata
            (wholeEdgePort_incidence data hdata hempty second) hb).symm
  | refl edge => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def wholeComponentAtom (data : MoleculeData) (hdata : data.WellFormed)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    data.incidence.MoleculeComponent → data.incidence.BondComponent Finset.univ :=
  Quotient.lift
    (fun edge => data.incidence.atomBondComponent Finset.univ
      ⟨data.incidence.portAtom (wholeEdgePort data hdata hempty edge), Finset.mem_univ _⟩)
    (fun _ _ hsame => edge_atom_component_eq_of_same_component data hdata hempty hsame)

/-- The existing atom owner and actual edge-port incidences identify whole
atom-bond components with complete molecule components, provided no empty
edge components are present. -/
def toyWholeAtomComponentEquiv (data : MoleculeData) (hdata : data.WellFormed)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    data.incidence.BondComponent Finset.univ ≃ data.incidence.MoleculeComponent where
  toFun := wholeAtomComponentOwner data hdata
  invFun := wholeComponentAtom data hdata hempty
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro a
    exact atom_component_eq_of_incident_same_edge data hdata
      (wholeEdgePort_incidence data hdata hempty
        (data.incidence.portEdge (data.incidence.bottomPortPair
          hdata.atomsHaveTwoBottomPorts a.1).first))
      (RawIncidence.edgeAtAtomOnBottom_portEdge
        (data.incidence.bottomPortPair hdata.atomsHaveTwoBottomPorts a.1).first_mem)
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      hdata.atomsHaveTwoBottomPorts _ _ edge
      (wholeEdgePort_incidence data hdata hempty edge)).symm

/-- The complete component assigned to an atom class is exactly the
existing canonical complete-component owner of that same original atom. -/
theorem toyWholeAtomComponentEquiv_atom (data : MoleculeData) (hdata : data.WellFormed)
    (hempty : data.incidence.emptyEndEdges = ∅) (a : data.incidence.AtomIn Finset.univ) :
    data.toyWholeAtomComponentEquiv hdata hempty
        (data.incidence.atomBondComponent Finset.univ a) =
      data.incidence.moleculeComponentOfAtom hdata.atomsHaveTwoBottomPorts a.1 := rfl

/-- The actual inverse sends any incident edge's complete component to
the bond component of its incident atom, independent of the selected port. -/
theorem toyWholeAtomComponentEquiv_symm_edge (data : MoleculeData)
    (hdata : data.WellFormed) (hempty : data.incidence.emptyEndEdges = ∅)
    {edge : data.incidence.Edge} {a : data.incidence.Atom} {side : Side}
    (ha : data.incidence.EdgeAtAtomOnSide a side edge) :
    (data.toyWholeAtomComponentEquiv hdata hempty).symm
        (data.incidence.moleculeComponentOfEdge edge) =
      data.incidence.atomBondComponent Finset.univ ⟨a, Finset.mem_univ a⟩ :=
  atom_component_eq_of_incident_same_edge data hdata
    (wholeEdgePort_incidence data hdata hempty edge) ha

/-- The whole atom-bond component number equals the number of actual
complete edge components, by the explicit owner equivalence above. -/
theorem toy_whole_bondComponentNumber_eq_moleculeComponent_card (data : MoleculeData)
    (hdata : data.WellFormed) (hempty : data.incidence.emptyEndEdges = ∅) :
    data.incidence.bondComponentNumber Finset.univ =
      Nat.card data.incidence.MoleculeComponent := by
  rw [RawIncidence.bondComponentNumber, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (data.toyWholeAtomComponentEquiv hdata hempty)

end
end Boltzmann.Molecule.MoleculeData
