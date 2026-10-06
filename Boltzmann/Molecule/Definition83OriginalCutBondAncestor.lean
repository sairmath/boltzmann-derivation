module

public import Boltzmann.Molecule.Definition812OriginalCutArity
public import Boltzmann.Molecule.Cutting.OvSegmentAtomAncestor

/-!
# Original ancestry of the actual local cut-bond endpoints

An arbitrary original bottom port and original top port incident to the same
new local bond must be its constructed ordered pair. The exact source-port
readers then identify their atoms with the genuine original ordered atoms,
whose strict index interval has already been proved to be a nonempty
original parent chain.

No target acyclicity or endpoint certificate is assumed. These are literal
original bond-associated ports. Inherited ports and the global finite-named
raw-incidence wrapper remain outside this local bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutBondAncestor

open Definition812OrderedCut
open OriginalPortBridge OriginalCutIncidence OriginalCutArity AtomAncestor

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (segment : M.OvSegment) (hmax : segment.IsMaximal)
variable (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
variable (selection : Finset M.Atom)
variable (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)

/-- Arbitrary actual bottom/top ports on a new bond decode in strict original
high-to-low atom order; the endpoint identities follow from the proved fiber. -/
theorem originalCutBond_endpoint_indices_lt
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .bond)
    (parent child : OriginalBondPort segment)
    (parentIncident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected parent = edge)
    (childIncident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected child = edge)
    (parentSide : M.portSide parent.val = .bottom)
    (childSide : M.portSide child.val = .top) :
    ((orderedOriginalBondPortEquiv hpath segment).symm parent).val.1.val <
      ((orderedOriginalBondPortEquiv hpath segment).symm child).val.1.val := by
  classical
  let A := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  let nonempty := originalSelectedIndices_nonempty
    hpath hacyclic segment hmax nonemptyAtoms selection selected
  let parentIndex := (orderedOriginalBondPortEquiv hpath segment).symm parent
  let childIndex := (orderedOriginalBondPortEquiv hpath segment).symm child
  have parentIndexSide : Incidence.portSide parentIndex = .bottom :=
    (orderedOriginalBondPortEquiv_symm_side hpath segment parent).trans parentSide
  have childIndexSide : Incidence.portSide childIndex = .top :=
    (orderedOriginalBondPortEquiv_symm_side hpath segment child).trans childSide
  obtain ⟨parentPort, childPort, fiber, _, bottom, top, _, _, ordered, _⟩ :=
    EdgeFormData.bond_ports_ordered A nonempty edge form
  have parentMember : parentIndex ∈ EdgeFormData.edgePorts A nonempty edge :=
    (EdgeFormData.mem_edgePorts_iff A nonempty edge parentIndex).mpr parentIncident
  have childMember : childIndex ∈ EdgeFormData.edgePorts A nonempty edge :=
    (EdgeFormData.mem_edgePorts_iff A nonempty edge childIndex).mpr childIncident
  rw [fiber, Finset.mem_insert, Finset.mem_singleton] at parentMember childMember
  have parentEq : parentIndex = parentPort := by
    rcases parentMember with equal | equal
    · exact equal
    · rw [equal, top] at parentIndexSide
      cases parentIndexSide
  have childEq : childIndex = childPort := by
    rcases childMember with equal | equal
    · rw [equal, bottom] at childIndexSide
      cases childIndexSide
    · exact equal
  change (Incidence.portAtom parentIndex).val < (Incidence.portAtom childIndex).val
  rw [parentEq, childEq]
  exact ordered

/-- A new local bond's arbitrary actual bottom/top endpoints are joined by
a nonempty chain of the ORIGINAL parent relation, not a numeric surrogate. -/
theorem originalCutBond_endpoints_transGen_parent
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .bond)
    (parent child : OriginalBondPort segment)
    (parentIncident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected parent = edge)
    (childIncident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected child = edge)
    (parentSide : M.portSide parent.val = .bottom)
    (childSide : M.portSide child.val = .top) :
    Relation.TransGen M.Parent (M.portAtom parent.val) (M.portAtom child.val) := by
  have ordered := originalCutBond_endpoint_indices_lt
    hpath hacyclic segment hmax nonemptyAtoms selection selected
    edge form parent child parentIncident childIncident parentSide childSide
  have chain := transGen_parent_atomBondCountIndex_of_lt
    hpath hacyclic segment hmax nonemptyAtoms
    ((orderedOriginalBondPortEquiv hpath segment).symm parent).val.1
    ((orderedOriginalBondPortEquiv hpath segment).symm child).val.1 ordered
  rw [orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms parent,
    orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms child] at chain
  exact chain

/-- The actual two original endpoint ports and their full fiber are derived
for every local bond. Their atoms retain a genuine original ancestor chain. -/
theorem originalCutBond_exists_original_endpoints
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .bond) :
    ∃ parent child : OriginalBondPort segment,
      originalBondCutEdgePorts hpath hacyclic segment hmax nonemptyAtoms selection selected edge =
        {parent, child} ∧ parent ≠ child ∧
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected parent = edge ∧
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected child = edge ∧
      M.portSide parent.val = .bottom ∧ M.portSide child.val = .top ∧
      Relation.TransGen M.Parent (M.portAtom parent.val) (M.portAtom child.val) := by
  classical
  let A := originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection
  let nonempty := originalSelectedIndices_nonempty
    hpath hacyclic segment hmax nonemptyAtoms selection selected
  let coordinates := orderedOriginalBondPortEquiv hpath segment
  obtain ⟨parentPort, childPort, fiber, distinct, bottom, top, _, _, _, _⟩ :=
    EdgeFormData.bond_ports_ordered A nonempty edge form
  have parentIncident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected (coordinates parentPort) = edge := by
    rw [originalBondCutPortEdge_apply_ordered]
    apply (EdgeFormData.mem_edgePorts_iff A nonempty edge parentPort).mp
    rw [fiber]
    exact Finset.mem_insert_self parentPort {childPort}
  have childIncident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected (coordinates childPort) = edge := by
    rw [originalBondCutPortEdge_apply_ordered]
    apply (EdgeFormData.mem_edgePorts_iff A nonempty edge childPort).mp
    rw [fiber]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self childPort)
  have parentSide : M.portSide (coordinates parentPort).val = .bottom :=
    (orderedOriginalBondPortEquiv_side hpath segment parentPort).trans bottom
  have childSide : M.portSide (coordinates childPort).val = .top :=
    (orderedOriginalBondPortEquiv_side hpath segment childPort).trans top
  refine ⟨coordinates parentPort, coordinates childPort, ?_,
    fun equal => distinct (coordinates.injective equal), parentIncident, childIncident,
    parentSide, childSide, ?_⟩
  · change (EdgeFormData.edgePorts A nonempty edge).map coordinates.toEmbedding = _
    rw [fiber, Finset.map_insert, Finset.map_singleton]
    rfl
  · exact originalCutBond_endpoints_transGen_parent
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge form
      (coordinates parentPort) (coordinates childPort) parentIncident childIncident parentSide childSide

end

end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutBondAncestor
