module

public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# The actual line graph of a single complete-component restriction

For the all-atom line graph, graph connectivity is exactly the complete
molecule connectivity used in paper Definition 4.3, on the molecule
structure of Definition 3.1. This includes a line with no atoms.
The endpoint square of a supplied component restriction is
derived from its actual port, edge, atom and line maps; no ordered bottom-port
choices are identified.

Consequently restriction to one complete component has a literal multigraph
isomorphism onto the corresponding original line-graph component. Vertices
decode to original particle lines and edges decode to original atom IDs.
This module needs no C-only premise and makes no history, oracle or physical
trajectory claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

namespace RawIncidence

variable (M : RawIncidence)

/-- Membership in the actual unordered endpoint pair is precisely an atom
incidence on that particle line. -/
theorem mem_lineEndpoints_iff_atomOnLine
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) (line : M.Line) :
    line ∈ M.lineEndpoints bottom atom ↔ M.AtomOnLine atom line := by
  rw [← M.mem_linesAtAtom atom line,
    M.linesAtAtom_eq_bottomLinesAtAtom path top bottom atom,
    M.bottomLinesAtAtom_eq_pair bottom atom]
  simp only [lineEndpoints, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem moleculeComponentOfLine_eq_of_atomOnLine
    (path : M.LinePathWellFormed) {atom : M.Atom} {first second : M.Line}
    (firstOn : M.AtomOnLine atom first)
    (secondOn : M.AtomOnLine atom second) :
    M.moleculeComponentOfLine path.lineEnds first =
      M.moleculeComponentOfLine path.lineEnds second := by
  rcases firstOn with ⟨firstPort, firstAtom, firstLine⟩
  rcases secondOn with ⟨secondPort, secondAtom, secondLine⟩
  have firstIncidence : M.EdgeAtAtomOnSide atom (M.portSide firstPort)
      (M.portEdge firstPort) := by
    rw [M.edgeAtAtomOnSide_iff]
    exact ⟨firstPort, firstAtom, rfl, rfl⟩
  have secondIncidence : M.EdgeAtAtomOnSide atom (M.portSide secondPort)
      (M.portEdge secondPort) := by
    rw [M.edgeAtAtomOnSide_iff]
    exact ⟨secondPort, secondAtom, rfl, rfl⟩
  have same : M.moleculeComponentOfEdge (M.portEdge firstPort) =
      M.moleculeComponentOfEdge (M.portEdge secondPort) :=
    (M.moleculeComponentOfEdge_eq_iff _ _).mpr
      (Relation.EqvGen.rel _ _
        ⟨atom, _, _, firstIncidence, secondIncidence⟩)
  rw [M.moleculeComponentOfEdge_eq_componentOfLine_of_owner path
    first _ firstLine,
    M.moleculeComponentOfEdge_eq_componentOfLine_of_owner path
      second _ secondLine] at same
  exact same

private theorem sameComponent_lineCollision_of_sameMoleculeComponent
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {first second : M.Edge}
    (same : M.SameMoleculeComponent first second) :
    (M.lineCollisionGraph bottom).SameComponent
      (M.lineOfEdge first) (M.lineOfEdge second) := by
  induction same with
  | rel first second adjacent =>
      rcases adjacent with ⟨atom, firstSide, secondSide, firstAt, secondAt⟩
      apply M.sameComponent_of_mem_linesAtAtom path top bottom atom
      · rcases (M.edgeAtAtomOnSide_iff _ _ _).mp firstAt with
          ⟨port, atAtom, _, atEdge⟩
        exact (M.mem_linesAtAtom atom _).mpr
          ⟨port, atAtom, congrArg M.lineOfEdge atEdge⟩
      · rcases (M.edgeAtAtomOnSide_iff _ _ _).mp secondAt with
          ⟨port, atAtom, _, atEdge⟩
        exact (M.mem_linesAtAtom atom _).mpr
          ⟨port, atAtom, congrArg M.lineOfEdge atEdge⟩
  | refl edge => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second

/-- The all-atom line graph has exactly the original complete molecule
components, including isolated atom-free particle lines. -/
theorem sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (first second : M.Line) :
    (M.lineCollisionGraph bottom).SameComponent first second ↔
      M.moleculeComponentOfLine path.lineEnds first =
        M.moleculeComponentOfLine path.lineEnds second := by
  constructor
  · intro same
    induction same with
    | rel first second adjacent =>
        rcases adjacent with ⟨atom, endpoints⟩
        have firstMember : first ∈ M.lineEndpoints bottom atom := by
          rw [show M.lineEndpoints bottom atom = Sym2.mk first second from endpoints]
          exact Sym2.mem_mk_left _ _
        have secondMember : second ∈ M.lineEndpoints bottom atom := by
          rw [show M.lineEndpoints bottom atom = Sym2.mk first second from endpoints]
          exact Sym2.mem_mk_right _ _
        exact M.moleculeComponentOfLine_eq_of_atomOnLine path
          ((M.mem_lineEndpoints_iff_atomOnLine path top bottom atom first).mp firstMember)
          ((M.mem_lineEndpoints_iff_atomOnLine path top bottom atom second).mp secondMember)
    | refl line => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  · intro same
    have edges : M.SameMoleculeComponent
        (path.lineEnds.bottomEndOf first).1
        (path.lineEnds.bottomEndOf second).1 :=
      (M.moleculeComponentOfEdge_eq_iff _ _).mp same
    simpa only [path.lineEnds.lineOfEdge_bottomEndOf] using
      M.sameComponent_lineCollision_of_sameMoleculeComponent path top bottom edges

/-- The original line-graph component of a complete molecule component,
represented by the line of the same actual edge representative. -/
def lineCollisionComponentOfMoleculeComponent
    (bottom : M.AtomsHaveTwoBottomPorts) (component : M.MoleculeComponent) :
    (M.lineCollisionGraph bottom).Component :=
  (M.lineCollisionGraph bottom).componentOf (M.lineOfEdge (Quotient.out component))

/-- The component representative above has exactly the original owner
fiber; its choice introduces no additional membership condition. -/
theorem componentOf_eq_lineCollisionComponent_iff
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (component : M.MoleculeComponent) (line : M.Line) :
    (M.lineCollisionGraph bottom).componentOf line =
        M.lineCollisionComponentOfMoleculeComponent bottom component ↔
      M.moleculeComponentOfLine path.lineEnds line = component := by
  have owner : M.moleculeComponentOfLine path.lineEnds
      (M.lineOfEdge (Quotient.out component)) = component :=
    (M.moleculeComponentOfEdge_eq_componentOfLine_of_owner path
      _ (Quotient.out component) rfl).symm.trans (Quotient.out_eq component)
  rw [lineCollisionComponentOfMoleculeComponent,
    (M.lineCollisionGraph bottom).componentOf_eq_iff,
    M.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq path top bottom,
    owner]

end RawIncidence

namespace ComponentRestrictionRealization

variable {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source target components)

private theorem line_mem_of_atomOnLine
    (atom : ComponentRestrictionAtom source components)
    {line : source.incidence.Line}
    (onLine : source.incidence.AtomOnLine atom.1 line) :
    line ∈ source.linesInMoleculeComponents
      realization.sourceWellFormed.lineEndWellFormed components := by
  rcases onLine with ⟨port, atAtom, owner⟩
  have incidence : source.incidence.EdgeAtAtomOnSide atom.1
      (source.incidence.portSide port) (source.incidence.portEdge port) := by
    rw [source.incidence.edgeAtAtomOnSide_iff]
    exact ⟨port, atAtom, rfl, rfl⟩
  let edge : ComponentRestrictionEdge source components :=
    ⟨source.incidence.portEdge port,
      realization.edge_mem_of_atom_mem atom.2 incidence⟩
  have member := (edge.line realization.sourceWellFormed).2
  change source.incidence.lineOfEdge (source.incidence.portEdge port) ∈
    source.linesInMoleculeComponents
      realization.sourceWellFormed.lineEndWellFormed components at member
  rwa [owner] at member

/-- Atom-on-line incidence commutes with the SAME actual restriction maps. -/
theorem atomOnLine_iff
    (atom : ComponentRestrictionAtom source components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    target.incidence.AtomOnLine (realization.atomEquiv atom)
        (realization.lineEquiv line) ↔
      source.incidence.AtomOnLine atom.1 line.1 := by
  constructor
  · rintro ⟨port, atAtom, owner⟩
    let retained := realization.portEquiv.symm port
    have named : realization.portEquiv retained = port :=
      realization.portEquiv.apply_symm_apply port
    have atomEq : retained.atom = atom := by
      apply realization.atomEquiv.injective
      rw [← realization.portAtom_map, named]
      exact atAtom
    have lineEq : retained.edge.line realization.sourceWellFormed = line := by
      apply realization.lineEquiv.injective
      rw [← realization.lineOfEdge_map, ← realization.portEdge_map, named]
      exact owner
    exact ⟨retained.1, congrArg Subtype.val atomEq,
      congrArg Subtype.val lineEq⟩
  · rintro ⟨port, atAtom, owner⟩
    have incidence : source.incidence.EdgeAtAtomOnSide atom.1
        (source.incidence.portSide port) (source.incidence.portEdge port) := by
      rw [source.incidence.edgeAtAtomOnSide_iff]
      exact ⟨port, atAtom, rfl, rfl⟩
    have edgeMember := realization.edge_mem_of_atom_mem atom.2 incidence
    let retained : ComponentRestrictionPort source components := ⟨port, by
      rw [source.mem_portsInMoleculeComponents_iff]
      exact (source.mem_edgesInMoleculeComponents_iff components _).mp edgeMember⟩
    refine ⟨realization.portEquiv retained, ?_, ?_⟩
    · rw [realization.portAtom_map]
      apply congrArg realization.atomEquiv
      exact Subtype.ext atAtom
    · rw [realization.portEdge_map, realization.lineOfEdge_map]
      apply congrArg realization.lineEquiv
      exact Subtype.ext owner

/-- Decode the full unordered line-endpoint pair of every actual atom.
The proof uses port incidence, not an alignment of ordered presentations. -/
theorem lineEndpoints_selectedSource (atom : target.incidence.Atom) :
    source.incidence.lineEndpoints realization.sourceWellFormed.atomsHaveTwoBottomPorts
        (realization.atomEquiv.symm atom).1 =
      Sym2.map (fun line : target.incidence.Line => (realization.lineEquiv.symm line).1)
        (target.incidence.lineEndpoints
          realization.targetWellFormed.atomsHaveTwoBottomPorts atom) := by
  apply Sym2.ext
  intro line
  rw [source.incidence.mem_lineEndpoints_iff_atomOnLine
    realization.sourceWellFormed.linePathWellFormed
    realization.sourceWellFormed.atomsHaveTwoTopPorts
    realization.sourceWellFormed.atomsHaveTwoBottomPorts]
  constructor
  · intro onLine
    let retained : ComponentRestrictionLine source
        realization.sourceWellFormed.lineEndWellFormed components :=
      ⟨line, realization.line_mem_of_atomOnLine
        (realization.atomEquiv.symm atom) onLine⟩
    apply Sym2.mem_map.mpr
    refine ⟨realization.lineEquiv retained, ?_, ?_⟩
    · apply (target.incidence.mem_lineEndpoints_iff_atomOnLine
        realization.targetWellFormed.linePathWellFormed
        realization.targetWellFormed.atomsHaveTwoTopPorts
        realization.targetWellFormed.atomsHaveTwoBottomPorts atom _).mpr
      have mapped := (realization.atomOnLine_iff
        (realization.atomEquiv.symm atom) retained).mpr onLine
      simpa only [Equiv.apply_symm_apply] using mapped
    · exact congrArg Subtype.val (realization.lineEquiv.symm_apply_apply retained)
  · intro member
    obtain ⟨original, originalMember, equal⟩ := Sym2.mem_map.mp member
    have onLine := (target.incidence.mem_lineEndpoints_iff_atomOnLine
      realization.targetWellFormed.linePathWellFormed
      realization.targetWellFormed.atomsHaveTwoTopPorts
      realization.targetWellFormed.atomsHaveTwoBottomPorts atom original).mp originalMember
    have decoded := (realization.atomOnLine_iff
      (realization.atomEquiv.symm atom) (realization.lineEquiv.symm original)).mp
      (by simpa only [Equiv.apply_symm_apply] using onLine)
    rwa [equal] at decoded

variable {component : source.incidence.MoleculeComponent}
    (single : ComponentRestrictionRealization source target {component})

private theorem line_mem_singleton_iff_componentVertex (line : source.incidence.Line) :
    line ∈ source.linesInMoleculeComponents
        single.sourceWellFormed.lineEndWellFormed {component} ↔
      (source.incidence.lineCollisionGraph
        single.sourceWellFormed.atomsHaveTwoBottomPorts).componentOf line =
      source.incidence.lineCollisionComponentOfMoleculeComponent
        single.sourceWellFormed.atomsHaveTwoBottomPorts component := by
  rw [source.mem_linesInMoleculeComponents_iff,
    MoleculeData.LineInMoleculeComponents, Finset.mem_singleton,
    source.incidence.componentOf_eq_lineCollisionComponent_iff
      single.sourceWellFormed.linePathWellFormed
      single.sourceWellFormed.atomsHaveTwoTopPorts
      single.sourceWellFormed.atomsHaveTwoBottomPorts]

private theorem atom_mem_singleton_iff_componentEdge (atom : source.incidence.Atom) :
    atom ∈ source.atomsInMoleculeComponents {component} ↔
      (source.incidence.lineCollisionGraph
        single.sourceWellFormed.atomsHaveTwoBottomPorts).EdgeInComponent
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          single.sourceWellFormed.atomsHaveTwoBottomPorts component) atom := by
  constructor
  · intro retained line member
    apply (single.line_mem_singleton_iff_componentVertex line).mp
    apply single.line_mem_of_atomOnLine ⟨atom, retained⟩
    exact (source.incidence.mem_lineEndpoints_iff_atomOnLine
      single.sourceWellFormed.linePathWellFormed
      single.sourceWellFormed.atomsHaveTwoTopPorts
      single.sourceWellFormed.atomsHaveTwoBottomPorts atom line).mp member
  · intro belongs
    let pair := source.incidence.bottomPortPair
      single.sourceWellFormed.atomsHaveTwoBottomPorts atom
    let edge := source.incidence.portEdge pair.first
    have incidence : source.incidence.EdgeAtAtomOnSide atom .bottom edge :=
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem
    have endpoint : source.incidence.lineOfEdge edge ∈
        source.incidence.lineEndpoints single.sourceWellFormed.atomsHaveTwoBottomPorts atom :=
      Sym2.mem_mk_left _ _
    have selected := (single.line_mem_singleton_iff_componentVertex
      (source.incidence.lineOfEdge edge)).mpr (belongs _ endpoint)
    have owner : source.incidence.moleculeComponentOfLine
        single.sourceWellFormed.lineEndWellFormed
        (source.incidence.lineOfEdge edge) = component := by
      simpa only [source.mem_linesInMoleculeComponents_iff,
        MoleculeData.LineInMoleculeComponents, Finset.mem_singleton] using selected
    rw [source.mem_atomsInMoleculeComponents_iff]
    refine ⟨edge, .bottom, ?_, incidence⟩
    change source.incidence.moleculeComponentOfEdge edge ∈ {component}
    rw [Finset.mem_singleton]
    exact (source.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      single.sourceWellFormed.linePathWellFormed _ edge rfl).trans owner

/-- Actual inverse line decoding onto the original component's vertex fiber. -/
def lineEquivComponentVertex : target.incidence.Line ≃
    (source.incidence.lineCollisionGraph
      single.sourceWellFormed.atomsHaveTwoBottomPorts).ComponentVertex
      (source.incidence.lineCollisionComponentOfMoleculeComponent
        single.sourceWellFormed.atomsHaveTwoBottomPorts component) where
  toFun line := ⟨(single.lineEquiv.symm line).1,
    (single.line_mem_singleton_iff_componentVertex _).mp (single.lineEquiv.symm line).2⟩
  invFun line := single.lineEquiv ⟨line.1,
    (single.line_mem_singleton_iff_componentVertex _).mpr line.2⟩
  left_inv line := single.lineEquiv.apply_symm_apply line
  right_inv line := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val (single.lineEquiv.symm_apply_apply _)

/-- Actual inverse atom decoding onto the original component's edge fiber. -/
def atomEquivComponentEdge : target.incidence.Atom ≃
    (source.incidence.lineCollisionGraph
      single.sourceWellFormed.atomsHaveTwoBottomPorts).ComponentEdge
      (source.incidence.lineCollisionComponentOfMoleculeComponent
        single.sourceWellFormed.atomsHaveTwoBottomPorts component) where
  toFun atom := ⟨(single.atomEquiv.symm atom).1,
    (single.atom_mem_singleton_iff_componentEdge _).mp (single.atomEquiv.symm atom).2⟩
  invFun atom := single.atomEquiv ⟨atom.1,
    (single.atom_mem_singleton_iff_componentEdge _).mpr atom.2⟩
  left_inv atom := single.atomEquiv.apply_symm_apply atom
  right_inv atom := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val (single.atomEquiv.symm_apply_apply _)

/-- The actual all-atom line graph of a one-component restriction is the
literal component subgraph of the original all-atom line graph. -/
def lineCollisionGraphIsoComponent :
    FiniteUndirectedMultigraphIso
      (target.incidence.lineCollisionGraph single.targetWellFormed.atomsHaveTwoBottomPorts)
      ((source.incidence.lineCollisionGraph single.sourceWellFormed.atomsHaveTwoBottomPorts).componentSubgraph
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          single.sourceWellFormed.atomsHaveTwoBottomPorts component)) where
  vertexEquiv := single.lineEquivComponentVertex
  edgeEquiv := single.atomEquivComponentEdge
  endpoints_map atom := by
    let graph := source.incidence.lineCollisionGraph
      single.sourceWellFormed.atomsHaveTwoBottomPorts
    let owner := source.incidence.lineCollisionComponentOfMoleculeComponent
      single.sourceWellFormed.atomsHaveTwoBottomPorts component
    let edge := single.atomEquivComponentEdge atom
    apply Sym2.map.injective (fun _ _ equal => Subtype.ext equal)
    change Sym2.map Subtype.val
        (Sym2.map (graph.toComponentVertex owner) (graph.endpoints edge.1)) =
      Sym2.map Subtype.val
        (Sym2.map single.lineEquivComponentVertex
          (target.incidence.lineEndpoints single.targetWellFormed.atomsHaveTwoBottomPorts atom))
    rw [Sym2.map_map, Sym2.map_map]
    calc
      Sym2.map (Subtype.val ∘ graph.toComponentVertex owner) (graph.endpoints edge.1) =
          Sym2.map id (graph.endpoints edge.1) := by
        apply Sym2.map_congr
        intro line member
        change (graph.toComponentVertex owner line).1 = line
        rw [graph.toComponentVertex_of_mem (edge.2 line member)]
      _ = graph.endpoints edge.1 := congrFun Sym2.map_id _
      _ = _ := single.lineEndpoints_selectedSource atom

/-- The graph vertex reader retains the exact original line decoder. -/
theorem lineCollisionGraphIsoComponent_vertex_val (line : target.incidence.Line) :
    (single.lineCollisionGraphIsoComponent.vertexEquiv line).1 =
      (single.lineEquiv.symm line).1 := rfl

/-- The graph edge reader retains the exact original atom decoder. -/
theorem lineCollisionGraphIsoComponent_edge_val (atom : target.incidence.Atom) :
    (single.lineCollisionGraphIsoComponent.edgeEquiv atom).1 =
      (single.atomEquiv.symm atom).1 := rfl

/-- Circuit rank is preserved on the genuine original component subgraph. -/
theorem lineCollisionGraph_circuitRank_eq_component :
    (target.incidence.lineCollisionGraph single.targetWellFormed.atomsHaveTwoBottomPorts).circuitRank =
      ((source.incidence.lineCollisionGraph single.sourceWellFormed.atomsHaveTwoBottomPorts).componentSubgraph
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          single.sourceWellFormed.atomsHaveTwoBottomPorts component)).circuitRank :=
  single.lineCollisionGraphIsoComponent.circuitRank_eq

end ComponentRestrictionRealization

end

end Boltzmann.Molecule
