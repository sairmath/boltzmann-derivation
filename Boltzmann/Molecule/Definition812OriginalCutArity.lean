module

public import Boltzmann.Molecule.Definition812OriginalCutIncidence
public import Boltzmann.Molecule.Definition812OrderedCutEdgeForm

/-!
# Actual original-port fibers of the new cut edges

The finite fibers of the independently constructed cut incidence are mapped
through the proved literal source-port equivalence. Their membership agrees
with the NEW incidence on the SAME original M.Port subtype. Edge forms and
one/two-port arities are derived, not assumed as output certificates.

Inherited nonbond ports remain outside this block. No original-edge
commutation, phase equality, global output, or operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutArity

open Definition812OrderedCut
open OriginalPortBridge OriginalCutIncidence

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (segment : M.OvSegment) (hmax : segment.IsMaximal)
variable (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
variable (selection : Finset M.Atom)
variable (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)

/-- The exact new edge form, evaluated on the actual original selection. -/
def originalBondCutEdgeForm
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected) :
    EdgeForm :=
  EdgeFormData.edgeForm
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
    edge

/-- Finite fibers of literal original ports, not a new same-sized carrier. -/
def originalBondCutEdgePorts
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected) :
    Finset (OriginalBondPort segment) :=
  (EdgeFormData.edgePorts
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)
    edge).map (orderedOriginalBondPortEquiv hpath segment).toEmbedding

/-- The finite fibers agree with the independently constructed actual map. -/
theorem mem_originalBondCutEdgePorts_iff
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (port : OriginalBondPort segment) :
    port ∈ originalBondCutEdgePorts hpath hacyclic segment hmax nonemptyAtoms selection selected edge ↔
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port = edge := by
  classical
  constructor
  · intro member
    obtain ⟨ordered, incident, same⟩ := Finset.mem_map.mp member
    change orderedOriginalBondPortEquiv hpath segment ordered = port at same
    rw [← same, originalBondCutPortEdge_apply_ordered]
    exact (EdgeFormData.mem_edgePorts_iff _ _ edge ordered).mp incident
  · intro incident
    apply Finset.mem_map.mpr
    refine ⟨(orderedOriginalBondPortEquiv hpath segment).symm port, ?_, ?_⟩
    · exact (EdgeFormData.mem_edgePorts_iff _ _ edge _).mpr incident
    · exact (orderedOriginalBondPortEquiv hpath segment).apply_symm_apply port

/-- No newly declared edge is absent from the actual original-port incidence. -/
theorem originalBondCutEdgePorts_nonempty
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected) :
    (originalBondCutEdgePorts hpath hacyclic segment hmax nonemptyAtoms selection selected edge).Nonempty := by
  obtain ⟨port, incident⟩ := originalBondCutPortEdge_surjective
    hpath hacyclic segment hmax nonemptyAtoms selection selected edge
  exact ⟨port, (mem_originalBondCutEdgePorts_iff
    hpath hacyclic segment hmax nonemptyAtoms selection selected edge port).mpr incident⟩

/-- A declared bond has exactly two actual source ports, derived from the
constructed successor incidence and exact source-port equivalence. -/
theorem originalBondCutEdgePorts_card_of_bond
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .bond) :
    (originalBondCutEdgePorts hpath hacyclic segment hmax nonemptyAtoms selection selected edge).card = 2 := by
  rw [originalBondCutEdgePorts, Finset.card_map]
  exact EdgeFormData.card_edgePorts_of_bond _ _ edge form

/-- A declared nonempty end has exactly one actual source port. -/
theorem originalBondCutEdgePorts_card_of_nonemptyEnd
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (status : EndStatus)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .nonemptyEnd status) :
    (originalBondCutEdgePorts hpath hacyclic segment hmax nonemptyAtoms selection selected edge).card = 1 := by
  rw [originalBondCutEdgePorts, Finset.card_map]
  exact EdgeFormData.card_edgePorts_of_nonemptyEnd _ _ edge status form

/-- One-port arity is an exact uniqueness statement about the actual map. -/
theorem originalBondCut_nonemptyEnd_unique_port
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (status : EndStatus)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .nonemptyEnd status) :
    ∃! port : OriginalBondPort segment,
      originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected port = edge := by
  classical
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp
    (originalBondCutEdgePorts_card_of_nonemptyEnd
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge status form)
  refine ⟨port, ?_, ?_⟩
  · apply (mem_originalBondCutEdgePorts_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge port).mp
    rw [singleton]
    exact Finset.mem_singleton_self port
  · intro other incident
    have member := (mem_originalBondCutEdgePorts_iff
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge other).mpr incident
    rw [singleton, Finset.mem_singleton] at member
    exact member

end
end Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutArity
