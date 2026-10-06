module

public import Boltzmann.Molecule.Definition83GeneralCutLinePath
public import Boltzmann.Molecule.Recollision

/-!
# Selection preservation along actual general-cut bonds

Definition 8.3 changes only mixed maximal original ov-segments. Each new
bond in such a segment joins two actual selected original atoms. Every
untouched original bond has endpoints of the same selection status: an
oppositely selected pair would make its genuine maximal class mixed.

Consequently the actual relined cut incidence has no bond across the
selection boundary, and selection is constant along its actual atom-bond
components. This is not an assignment of complete edge components: empty
ends are still retained and require their own prescribed free-side choice.
Initial links have not been discarded or asserted internal to either side.
No output no-crossing or component certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutSelection

open Definition812OrderedCut
open OriginalPortBridge OriginalCutIncidence OriginalCutArity AffectedSegmentPorts
open GeneralCutRaw GeneralCutArity GeneralCutLinePath

noncomputable section

variable {M : RawIncidence}

private theorem ordered_bond_port_selected {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (edge : Incidence.CutEdge A nonempty)
    (form : EdgeFormData.edgeForm A nonempty edge = .bond)
    (port : Incidence.OrderedPort q)
    (incident : Incidence.portEdge A nonempty port = edge) :
    Incidence.portAtom port ∈ A := by
  classical
  obtain ⟨parent, child, fiber, _, _, _, parentSelected, childSelected, _⟩ :=
    EdgeFormData.bond_ports_ordered A nonempty edge form
  have member := (EdgeFormData.mem_edgePorts_iff A nonempty edge port).mpr incident
  rw [fiber, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with same | same
  · simpa only [same] using parentSelected
  · simpa only [same] using childSelected

/-- Every literal original port of a newly constructed local bond belongs
to an actually selected atom, by the exact indexed port reader. -/
theorem originalBondCut_bond_port_selected
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (edge : OriginalBondCutEdge hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (form : originalBondCutEdgeForm
      hpath hacyclic segment hmax nonemptyAtoms selection selected edge = .bond)
    (port : OriginalBondPort segment)
    (incident : originalBondCutPortEdge
      hpath hacyclic segment hmax nonemptyAtoms selection selected port = edge) :
    M.portAtom port.val ∈ selection := by
  have indexSelected := ordered_bond_port_selected
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty
      hpath hacyclic segment hmax nonemptyAtoms selection selected)
    edge form ((orderedOriginalBondPortEquiv hpath segment).symm port) incident
  change ((orderedOriginalBondPortEquiv hpath segment).symm port).val.1 ∈
    originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection at indexSelected
  have originalSelected := (mem_originalSelectedIndices
    hpath hacyclic segment hmax nonemptyAtoms selection _).mp indexSelected
  simpa only [orderedOriginalBondPortEquiv_symm_atom
    hpath hacyclic segment hmax nonemptyAtoms port] using originalSelected

private theorem portAtom_mem_canonicalOriginalSegment
    (hpath : M.LinePathWellFormed) (edge : M.Edge) (port : M.Port)
    (incident : M.portEdge port = edge) :
    M.portAtom port ∈
      M.segmentAtoms (canonicalOriginalSegment hpath (M.maximalOvSegmentOf edge)).firstEdge := by
  apply (M.mem_segmentAtoms _ _).mpr
  refine ⟨port, rfl, ?_⟩
  rw [incident]
  apply (canonicalOriginalSegment hpath (M.maximalOvSegmentOf edge)).sameMaximalOvSegment_firstEdge_of_mem
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact M.mem_maximalOvSegmentOf edge

/-- An untouched original bond cannot have opposite selection statuses at
its actual incident ports: those same atoms witness a mixed maximal class. -/
theorem untouchedOriginalBond_port_selection_iff
    (hpath : M.LinePathWellFormed) (selection : Finset M.Atom)
    (edge : UntouchedOriginalEdge hpath selection) (form : M.edgeForm edge.val = .bond)
    (first second : M.Port)
    (firstIncident : M.portEdge first = edge.val)
    (secondIncident : M.portEdge second = edge.val) :
    M.portAtom first ∈ selection ↔ M.portAtom second ∈ selection := by
  classical
  have firstMember := portAtom_mem_canonicalOriginalSegment hpath edge.val first firstIncident
  have secondMember := portAtom_mem_canonicalOriginalSegment hpath edge.val second secondIncident
  constructor
  · intro firstSelected
    by_contra secondUnselected
    exact edge.property ⟨form,
      ⟨M.portAtom first, firstMember, firstSelected⟩,
      ⟨M.portAtom second, secondMember, secondUnselected⟩⟩
  · intro secondSelected
    by_contra firstUnselected
    exact edge.property ⟨form,
      ⟨M.portAtom second, secondMember, secondSelected⟩,
      ⟨M.portAtom first, firstMember, firstUnselected⟩⟩

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- The affected global block retains the proved selected atom identity at
every actual port of each new bond. -/
theorem generalCutRaw_affected_bond_port_selected
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedClassCutEdge hpath hacyclic selection edgeClass)
    (form : (generalCutRaw hpath hacyclic selection).edgeForm
      (generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) = .bond)
    (port : M.Port)
    (incident : (generalCutRaw hpath hacyclic selection).portEdge port =
      generalCutEdgeNaming hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩)) :
    M.portAtom port ∈ selection := by
  obtain ⟨localPort, samePort, localIncident⟩ :=
    (generalCutRaw_affected_fiber hpath hacyclic selection edgeClass edge port).mp incident
  rw [generalCutRaw_edgeForm_named] at form
  have selected := originalBondCut_bond_port_selected hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass)
    edge form localPort localIncident
  simpa only [samePort] using selected

/-- Every actual output bond has one selection status across all its real
ports. Relining does not change these original atom/port identities. -/
theorem generalCutIncidence_bond_port_selection_iff
    (edge : (generalCutIncidence hpath hacyclic selection).Edge)
    (form : (generalCutIncidence hpath hacyclic selection).edgeForm edge = .bond)
    (first second : M.Port)
    (firstIncident : (generalCutIncidence hpath hacyclic selection).portEdge first = edge)
    (secondIncident : (generalCutIncidence hpath hacyclic selection).portEdge second = edge) :
    M.portAtom first ∈ selection ↔ M.portAtom second ∈ selection := by
  change (generalCutRaw hpath hacyclic selection).edgeForm edge = .bond at form
  change (generalCutRaw hpath hacyclic selection).portEdge first = edge at firstIncident
  change (generalCutRaw hpath hacyclic selection).portEdge second = edge at secondIncident
  obtain ⟨original | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hpath hacyclic selection).surjective edge
  · have originalForm :=
      (generalCutRaw_untouched_edgeForm hpath hacyclic selection original).symm.trans form
    exact untouchedOriginalBond_port_selection_iff hpath selection original originalForm first second
      ((generalCutRaw_untouched_fiber hpath hacyclic selection original first).mp firstIncident)
      ((generalCutRaw_untouched_fiber hpath hacyclic selection original second).mp secondIncident)
  · have firstSelected := generalCutRaw_affected_bond_port_selected hpath hacyclic selection
      edgeClass localEdge form first firstIncident
    have secondSelected := generalCutRaw_affected_bond_port_selected hpath hacyclic selection
      edgeClass localEdge form second secondIncident
    exact ⟨fun _ => secondSelected, fun _ => firstSelected⟩

/-- Literal parent/child endpoints of each actual output bond have the same
membership in the original selection. -/
theorem generalCutIncidence_parentVia_selection_iff
    (edge : (generalCutIncidence hpath hacyclic selection).Edge) (parent child : M.Atom)
    (via : (generalCutIncidence hpath hacyclic selection).ParentVia edge parent child) :
    parent ∈ selection ↔ child ∈ selection := by
  obtain ⟨p, pa, _, pe⟩ :=
    ((generalCutIncidence hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp via.2.1
  obtain ⟨q, qa, _, qe⟩ :=
    ((generalCutIncidence hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mp via.2.2
  change M.portAtom p = parent at pa
  change M.portAtom q = child at qa
  simpa only [pa, qa] using
    generalCutIncidence_bond_port_selection_iff hpath hacyclic selection edge via.1 p q pe qe

/-- Actual directed parent steps do not cross the original selection. -/
theorem generalCutIncidence_parent_selection_iff (parent child : M.Atom)
    (step : (generalCutIncidence hpath hacyclic selection).Parent parent child) :
    parent ∈ selection ↔ child ∈ selection := by
  obtain ⟨edge, via⟩ := step
  exact generalCutIncidence_parentVia_selection_iff hpath hacyclic selection edge parent child via

/-- Actual undirected bond adjacency does not cross the selection either. -/
theorem generalCutIncidence_bondAdjacent_selection_iff (first second : M.Atom)
    (adjacent : (generalCutIncidence hpath hacyclic selection).BondAdjacent first second) :
    first ∈ selection ↔ second ∈ selection := by
  rcases adjacent with forward | backward
  · exact generalCutIncidence_parent_selection_iff hpath hacyclic selection first second forward
  · exact (generalCutIncidence_parent_selection_iff
      hpath hacyclic selection second first backward).symm

/-- Selection is constant along the genuine bond-component relation on any
induced atom carrier, without a component-separation hypothesis. -/
theorem generalCutIncidence_sameBondComponentWithin_selection_iff
    (region : Finset M.Atom)
    (first second : (generalCutIncidence hpath hacyclic selection).AtomIn region)
    (connected : (generalCutIncidence hpath hacyclic selection).SameBondComponentWithin
      region first second) :
    first.val ∈ selection ↔ second.val ∈ selection := by
  induction connected with
  | rel a b adjacent =>
      exact generalCutIncidence_bondAdjacent_selection_iff
        hpath hacyclic selection a.val b.val adjacent
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- The same invariance for the existing simple-graph reachability API. -/
theorem generalCutIncidence_bondSimpleGraph_reachable_selection_iff
    (region : Finset M.Atom)
    (first second : (generalCutIncidence hpath hacyclic selection).AtomIn region)
    (connected : ((generalCutIncidence hpath hacyclic selection).bondSimpleGraph region).Reachable
      first second) :
    first.val ∈ selection ↔ second.val ∈ selection :=
  generalCutIncidence_sameBondComponentWithin_selection_iff hpath hacyclic selection region
    first second (((generalCutIncidence hpath hacyclic selection).bondSimpleGraph_reachable_iff
      region first second).mp connected)

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutSelection
