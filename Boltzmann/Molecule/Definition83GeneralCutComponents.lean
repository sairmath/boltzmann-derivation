module

public import Boltzmann.Molecule.Definition83GeneralCutSelection
public import Boltzmann.Molecule.Definition83GeneralCutData
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Complete-component allocation of the actual general cut

Complete components have actual output EDGES as their vertices, including
empty edges. The free predicate on an edge requires every incident atom to
belong to the original selection. It is vacuous on empty edges, as required
by Definition 8.3. Actual edge arities and the previously proved bond
selection theorem imply that this predicate is constant on complete
components. A free component is exactly an atom-free component or one
containing a selected atom; the fixed components are its complement.

Canonical component restrictions yield standalone well-formed outputs on
the derived exact carriers. They retain precisely internal initial links.
Cross-side initial links remain in the whole generalCutData, so these
results do NOT assert a linked disjoint-union isomorphism or any SAME-Q,
prescribed-variable, singular-operator, or integral correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutComponents

open RawIncidence.OvSegment
open GeneralCutLinePath GeneralCutSelection GeneralCutData
open Classical

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

private abbrev cutData : MoleculeData := generalCutData data wellFormed selection

private theorem cut_edge_port_selection_iff
    (edge : (cutData data wellFormed selection).incidence.Edge)
    (first second : data.incidence.Port)
    (firstIncident : (cutData data wellFormed selection).incidence.portEdge first = edge)
    (secondIncident : (cutData data wellFormed selection).incidence.portEdge second = edge) :
    data.incidence.portAtom first ∈ selection ↔ data.incidence.portAtom second ∈ selection := by
  classical
  have hcut := generalCutData_wellFormed data wellFormed selection
  cases form : (cutData data wellFormed selection).incidence.edgeForm edge with
  | bond =>
      exact generalCutIncidence_bond_port_selection_iff
        wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        edge form first second firstIncident secondIncident
  | nonemptyEnd status =>
      obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp
        (hcut.nonemptyEndsHaveOnePort edge status form)
      have firstMember := ((cutData data wellFormed selection).incidence.mem_portsOfEdge
        edge first).mpr firstIncident
      have secondMember := ((cutData data wellFormed selection).incidence.mem_portsOfEdge
        edge second).mpr secondIncident
      rw [singleton, Finset.mem_singleton] at firstMember secondMember
      rw [firstMember, secondMember]
  | emptyEnd =>
      have emptyPorts := (cutData data wellFormed selection).incidence.portsOfEdge_eq_empty_of_emptyEnd
        hcut.emptyEndsHaveNoPorts form
      have firstMember := ((cutData data wellFormed selection).incidence.mem_portsOfEdge
        edge first).mpr firstIncident
      rw [emptyPorts] at firstMember
      exact False.elim (Finset.notMem_empty first firstMember)

/-- Free edge allocation on the exact constructed edge carrier, with the
empty-edge convention implemented by the vacuous universal quantifier. -/
def GeneralCutEdgeFree (edge : (cutData data wellFormed selection).incidence.Edge) : Prop :=
  ∀ port : data.incidence.Port,
    (cutData data wellFormed selection).incidence.portEdge port = edge →
      data.incidence.portAtom port ∈ selection

/-- At an actual port, the edge allocation is exactly its original atom's
selection status, proved from the constructed arities and bond incidence. -/
theorem generalCutEdgeFree_iff_of_port
    (edge : (cutData data wellFormed selection).incidence.Edge)
    (port : data.incidence.Port)
    (incident : (cutData data wellFormed selection).incidence.portEdge port = edge) :
    GeneralCutEdgeFree data wellFormed selection edge ↔ data.incidence.portAtom port ∈ selection := by
  constructor
  · intro free
    exact free port incident
  · intro selected other otherIncident
    exact (cut_edge_port_selection_iff data wellFormed selection edge other port
      otherIncident incident).mpr selected

/-- Every actual empty output edge is allocated to the free side. -/
theorem generalCutEdgeFree_of_emptyEnd
    (edge : (cutData data wellFormed selection).incidence.Edge)
    (empty : (cutData data wellFormed selection).incidence.edgeForm edge = .emptyEnd) :
    GeneralCutEdgeFree data wellFormed selection edge := by
  intro port incident
  have emptyPorts := (cutData data wellFormed selection).incidence.portsOfEdge_eq_empty_of_emptyEnd
      (generalCutData_wellFormed data wellFormed selection).emptyEndsHaveNoPorts empty
  have member := ((cutData data wellFormed selection).incidence.mem_portsOfEdge edge port).mpr incident
  rw [emptyPorts] at member
  exact False.elim (Finset.notMem_empty port member)

/-- The free/fixed allocation is constant on complete EDGE components,
not merely on atom components. -/
theorem generalCutEdgeFree_iff_of_sameComponent
    {first second : (cutData data wellFormed selection).incidence.Edge}
    (same : (cutData data wellFormed selection).incidence.SameMoleculeComponent first second) :
    GeneralCutEdgeFree data wellFormed selection first ↔
      GeneralCutEdgeFree data wellFormed selection second := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨atom, firstSide, secondSide, firstIncident, secondIncident⟩ := adjacent
      obtain ⟨p, pa, _, pe⟩ :=
        ((cutData data wellFormed selection).incidence.edgeAtAtomOnSide_iff _ _ _).mp firstIncident
      obtain ⟨q, qa, _, qe⟩ :=
        ((cutData data wellFormed selection).incidence.edgeAtAtomOnSide_iff _ _ _).mp secondIncident
      change data.incidence.portAtom p = atom at pa
      change data.incidence.portAtom q = atom at qa
      have left := generalCutEdgeFree_iff_of_port data wellFormed selection first p pe
      have right := generalCutEdgeFree_iff_of_port data wellFormed selection second q qe
      rw [pa] at left
      rw [qa] at right
      exact left.trans right.symm
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- Actual complete components allocated to one output. True is free;
false is fixed. The image construction includes atom-free edge components. -/
def generalCutOutputComponents (side : Bool) :
    Finset (cutData data wellFormed selection).incidence.MoleculeComponent := by
  classical
  exact (Finset.univ.filter fun edge =>
    decide (GeneralCutEdgeFree data wellFormed selection edge) = side).image
      (cutData data wellFormed selection).incidence.moleculeComponentOfEdge

/-- A component's allocation is exactly that of every one of its real edges. -/
theorem generalCutOutput_component_mem_iff (side : Bool)
    (edge : (cutData data wellFormed selection).incidence.Edge) :
    (cutData data wellFormed selection).incidence.moleculeComponentOfEdge edge ∈
      generalCutOutputComponents data wellFormed selection side ↔
        decide (GeneralCutEdgeFree data wellFormed selection edge) = side := by
  classical
  constructor
  · intro member
    obtain ⟨other, selected, same⟩ := Finset.mem_image.mp member
    have freeIff := generalCutEdgeFree_iff_of_sameComponent data wellFormed selection
      (((cutData data wellFormed selection).incidence.moleculeComponentOfEdge_eq_iff _ _).mp same)
    simpa only [freeIff] using (Finset.mem_filter.mp selected).2
  · intro selected
    exact Finset.mem_image.mpr ⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, selected⟩, rfl⟩

/-- Every original port lies precisely on its original atom's output side. -/
theorem generalCutOutput_port_component_mem_iff (side : Bool) (port : data.incidence.Port) :
    (cutData data wellFormed selection).incidence.moleculeComponentOfEdge
      ((cutData data wellFormed selection).incidence.portEdge port) ∈
        generalCutOutputComponents data wellFormed selection side ↔
      decide (data.incidence.portAtom port ∈ selection) = side := by
  classical
  rw [generalCutOutput_component_mem_iff]
  rw [generalCutEdgeFree_iff_of_port data wellFormed selection _ port rfl]
  cases side <;> simp

/-- Exact actual atom carriers of both complete-component restrictions. -/
theorem generalCutOutput_atom_mem_iff (side : Bool) (atom : data.incidence.Atom) :
    atom ∈ (cutData data wellFormed selection).atomsInMoleculeComponents
      (generalCutOutputComponents data wellFormed selection side) ↔
        decide (atom ∈ selection) = side := by
  classical
  refine (MoleculeData.mem_atomsInMoleculeComponents_iff
    (cutData data wellFormed selection)
    (generalCutOutputComponents data wellFormed selection side) atom).trans ?_
  constructor
  · rintro ⟨edge, atomSide, chosen, incident⟩
    obtain ⟨port, pa, _, pe⟩ :=
      ((cutData data wellFormed selection).incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    change (cutData data wellFormed selection).incidence.moleculeComponentOfEdge edge ∈ _ at chosen
    rw [← pe, generalCutOutput_port_component_mem_iff] at chosen
    change data.incidence.portAtom port = atom at pa
    rwa [pa] at chosen
  · intro selected
    obtain ⟨port, member⟩ := Finset.card_pos.mp
      (show 0 < (data.incidence.bottomPortsAt atom).card by
        rw [wellFormed.atomsHaveTwoBottomPorts atom]
        omega)
    have pa := (data.incidence.mem_bottomPortsAt atom port).mp member
    refine ⟨(cutData data wellFormed selection).incidence.portEdge port, .bottom, ?_, ?_⟩
    · change (cutData data wellFormed selection).incidence.moleculeComponentOfEdge _ ∈ _
      rw [generalCutOutput_port_component_mem_iff, pa.1]
      exact selected
    · exact ((cutData data wellFormed selection).incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨port, pa.1, pa.2, rfl⟩

/-- Free components contain exactly the originally selected atoms. -/
theorem generalCutOutput_free_atoms :
    (cutData data wellFormed selection).atomsInMoleculeComponents
      (generalCutOutputComponents data wellFormed selection true) = selection := by
  classical
  ext atom
  exact (generalCutOutput_atom_mem_iff data wellFormed selection true atom).trans
    ⟨of_decide_eq_true, decide_eq_true⟩

/-- Fixed components contain exactly the original complementary atom set. -/
theorem generalCutOutput_fixed_atoms :
    (cutData data wellFormed selection).atomsInMoleculeComponents
      (generalCutOutputComponents data wellFormed selection false) = Finset.univ \ selection := by
  classical
  ext atom
  exact (generalCutOutput_atom_mem_iff data wellFormed selection false atom).trans
    ⟨fun notSelected => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, of_decide_eq_false notSelected⟩,
      fun member => decide_eq_false (Finset.mem_sdiff.mp member).2⟩

/-- The fixed complete components are exactly the complement of the free
ones, including when the complete component carrier is empty. -/
theorem generalCutOutput_fixed_component_iff
    (component : (cutData data wellFormed selection).incidence.MoleculeComponent) :
    component ∈ generalCutOutputComponents data wellFormed selection false ↔
      component ∉ generalCutOutputComponents data wellFormed selection true := by
  classical
  obtain ⟨edge, same⟩ := Quotient.exists_rep component
  change (cutData data wellFormed selection).incidence.moleculeComponentOfEdge edge = component at same
  rw [← same, generalCutOutput_component_mem_iff, generalCutOutput_component_mem_iff]
  cases decide (GeneralCutEdgeFree data wellFormed selection edge) <;> simp

/-- The exact output atom carriers partition the complete original carrier. -/
theorem generalCutOutput_atom_partition :
    (cutData data wellFormed selection).atomsInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection true) ∪
      (cutData data wellFormed selection).atomsInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection false) = Finset.univ ∧
    Disjoint
      ((cutData data wellFormed selection).atomsInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection true))
      ((cutData data wellFormed selection).atomsInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection false)) := by
  classical
  rw [generalCutOutput_free_atoms, generalCutOutput_fixed_atoms]
  change (selection ∪ (Finset.univ \ selection) : Finset data.incidence.Atom) = Finset.univ ∧
    Disjoint selection (Finset.univ \ selection)
  constructor
  · ext atom
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  · exact Finset.disjoint_left.mpr fun _ selected complement =>
      (Finset.mem_sdiff.mp complement).2 selected

/-- Carrier-exact membership of every actual output edge. -/
theorem generalCutOutput_edge_mem_iff (side : Bool)
    (edge : (cutData data wellFormed selection).incidence.Edge) :
    edge ∈ (cutData data wellFormed selection).edgesInMoleculeComponents
      (generalCutOutputComponents data wellFormed selection side) ↔
        decide (GeneralCutEdgeFree data wellFormed selection edge) = side := by
  rw [MoleculeData.mem_edgesInMoleculeComponents_iff]
  exact generalCutOutput_component_mem_iff data wellFormed selection side edge

/-- In particular all actual empty edges, including inherited empty lines,
belong to the free restriction. -/
theorem generalCutOutput_empty_edge_free
    (edge : (cutData data wellFormed selection).incidence.Edge)
    (empty : (cutData data wellFormed selection).incidence.edgeForm edge = .emptyEnd) :
    edge ∈ (cutData data wellFormed selection).edgesInMoleculeComponents
      (generalCutOutputComponents data wellFormed selection true) := by
  classical
  rw [generalCutOutput_edge_mem_iff]
  exact decide_eq_true (generalCutEdgeFree_of_emptyEnd data wellFormed selection edge empty)

/-- The two exact edge carriers partition all actual output edges. -/
theorem generalCutOutput_edge_partition :
    (cutData data wellFormed selection).edgesInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection true) ∪
      (cutData data wellFormed selection).edgesInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection false) = Finset.univ ∧
    Disjoint
      ((cutData data wellFormed selection).edgesInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection true))
      ((cutData data wellFormed selection).edgesInMoleculeComponents
        (generalCutOutputComponents data wellFormed selection false)) := by
  classical
  constructor
  · ext edge
    simp only [Finset.mem_union, generalCutOutput_edge_mem_iff, Finset.mem_univ]
    cases decide (GeneralCutEdgeFree data wellFormed selection edge) <;> simp
  · apply Finset.disjoint_left.mpr
    intro edge free fixed
    have hfree := (generalCutOutput_edge_mem_iff data wellFormed selection true edge).mp free
    have hfixed := (generalCutOutput_edge_mem_iff data wellFormed selection false edge).mp fixed
    rw [hfree] at hfixed
    cases hfixed

/-- The component criterion in Definition 8.3, including the explicit
atom-free convention. No nonempty-component hypothesis is needed. -/
theorem generalCutOutput_free_component_iff
    (component : (cutData data wellFormed selection).incidence.MoleculeComponent) :
    component ∈ generalCutOutputComponents data wellFormed selection true ↔
      (cutData data wellFormed selection).incidence.moleculeComponentAtoms component = ∅ ∨
      ∃ atom ∈ (cutData data wellFormed selection).incidence.moleculeComponentAtoms component,
        atom ∈ selection := by
  classical
  constructor
  · intro free
    by_cases nonempty : ((cutData data wellFormed selection).incidence.moleculeComponentAtoms
        component).Nonempty
    · obtain ⟨atom, member⟩ := nonempty
      right
      refine ⟨atom, member, ?_⟩
      obtain ⟨edge, side, same, incident⟩ :=
        ((cutData data wellFormed selection).incidence.mem_moleculeComponentAtoms _ _).mp member
      have selected : atom ∈ (cutData data wellFormed selection).atomsInMoleculeComponents
          (generalCutOutputComponents data wellFormed selection true) := by
        apply (MoleculeData.mem_atomsInMoleculeComponents_iff _ _ _).mpr
        refine ⟨edge, side, ?_, incident⟩
        change (cutData data wellFormed selection).incidence.moleculeComponentOfEdge edge ∈ _
        rwa [same]
      exact of_decide_eq_true
        ((generalCutOutput_atom_mem_iff data wellFormed selection true atom).mp selected)
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp nonempty)
  · rintro (empty | ⟨atom, member, selected⟩)
    · obtain ⟨edge, same⟩ := Quotient.exists_rep component
      change (cutData data wellFormed selection).incidence.moleculeComponentOfEdge edge = component at same
      have freeEdge : GeneralCutEdgeFree data wellFormed selection edge := by
        intro port incident
        have member : data.incidence.portAtom port ∈
            (cutData data wellFormed selection).incidence.moleculeComponentAtoms component := by
          apply ((cutData data wellFormed selection).incidence.mem_moleculeComponentAtoms _ _).mpr
          refine ⟨edge, data.incidence.portSide port, same, ?_⟩
          exact ((cutData data wellFormed selection).incidence.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨port, rfl, rfl, incident⟩
        rw [empty] at member
        exact False.elim (Finset.notMem_empty _ member)
      rw [← same, generalCutOutput_component_mem_iff]
      exact decide_eq_true freeEdge
    · obtain ⟨edge, side, same, incident⟩ :=
        ((cutData data wellFormed selection).incidence.mem_moleculeComponentAtoms _ _).mp member
      obtain ⟨port, pa, _, pe⟩ :=
        ((cutData data wellFormed selection).incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
      change data.incidence.portAtom port = atom at pa
      have selectedPort : data.incidence.portAtom port ∈ selection := by
        change (atom : data.incidence.Atom) ∈ selection at selected
        rw [pa]
        exact selected
      have freeEdge := (generalCutEdgeFree_iff_of_port data wellFormed selection edge port pe).mpr
        selectedPort
      rw [← same, generalCutOutput_component_mem_iff]
      exact decide_eq_true freeEdge

/-- The actual standalone output, retaining all and only internal links. -/
def generalCutOutputData (side : Bool) : MoleculeData :=
  componentRestrictionData (cutData data wellFormed selection)
    (generalCutData_wellFormed data wellFormed selection)
    (generalCutOutputComponents data wellFormed selection side)

/-- Full implemented output well-formedness is derived from the actual
whole cut and the unconditional canonical restriction theorem. -/
theorem generalCutOutputData_wellFormed (side : Bool) :
    (generalCutOutputData data wellFormed selection side).WellFormed :=
  ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (generalCutData_wellFormed data wellFormed selection) _

/-- Exact atoms, edges, ports, lines, layers and INTERNAL initial links of
the standalone output. Cross-side links are not claimed to be reconstructed. -/
def generalCutOutputRealization (side : Bool) :
    ComponentRestrictionRealization (cutData data wellFormed selection)
      (generalCutOutputData data wellFormed selection side)
      (generalCutOutputComponents data wellFormed selection side) :=
  ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    (generalCutData_wellFormed data wellFormed selection) _

/-- Decode each standalone atom to precisely its original selected or
complementary atom, not an unrelated same-cardinality carrier. -/
def generalCutOutputAtomEquiv (side : Bool) :
    (generalCutOutputData data wellFormed selection side).incidence.Atom ≃
      {atom : data.incidence.Atom // decide (atom ∈ selection) = side} :=
  (componentRestrictionAtomNaming (cutData data wellFormed selection)
    (generalCutOutputComponents data wellFormed selection side)).symm.trans
      (Equiv.subtypeEquivRight (generalCutOutput_atom_mem_iff data wellFormed selection side))

/-- Decode standalone edges to the exact constructed whole-cut edge carrier
on the allocated side, including every atom-free edge on the free side. -/
def generalCutOutputEdgeEquiv (side : Bool) :
    (generalCutOutputData data wellFormed selection side).incidence.Edge ≃
      {edge : (cutData data wellFormed selection).incidence.Edge //
        decide (GeneralCutEdgeFree data wellFormed selection edge) = side} :=
  (componentRestrictionEdgeNaming (cutData data wellFormed selection)
    (generalCutOutputComponents data wellFormed selection side)).symm.trans
      (Equiv.subtypeEquivRight (generalCutOutput_edge_mem_iff data wellFormed selection side))

/-- The retained port carrier is exactly the original atom-side selection,
with no inherited source port removed from its correct output side. -/
theorem generalCutOutput_port_mem_iff (side : Bool) (port : data.incidence.Port) :
    port ∈ (cutData data wellFormed selection).portsInMoleculeComponents
      (generalCutOutputComponents data wellFormed selection side) ↔
        decide (data.incidence.portAtom port ∈ selection) = side := by
  exact (MoleculeData.mem_portsInMoleculeComponents_iff
    (cutData data wellFormed selection)
    (generalCutOutputComponents data wellFormed selection side) port).trans
      (generalCutOutput_port_component_mem_iff data wellFormed selection side port)

/-- Literal original-port decoder for each standalone output. -/
def generalCutOutputPortEquiv (side : Bool) :
    (generalCutOutputData data wellFormed selection side).incidence.Port ≃
      {port : data.incidence.Port // decide (data.incidence.portAtom port ∈ selection) = side} :=
  (componentRestrictionPortNaming (cutData data wellFormed selection)
    (generalCutOutputComponents data wellFormed selection side)).symm.trans
      (Equiv.subtypeEquivRight (generalCutOutput_port_mem_iff data wellFormed selection side))

end
end Boltzmann.Molecule.MoleculeData.GeneralCutComponents
