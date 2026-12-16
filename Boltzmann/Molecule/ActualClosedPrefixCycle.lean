module

public import Boltzmann.Molecule.ActualClosedPrefixConnection
public import Boltzmann.Molecule.ActualPrefixBondGraph
public import Boltzmann.Molecule.ActualPrefixLineGraph
public import Boltzmann.Molecule.ComponentRecollisionLineGraphRank
public import Boltzmann.Molecule.ActualThinComponentOwner

/-!
# The PARTICULAR actual closed-prefix component carries the original cycle

Definition 3.19 and Proposition 12.9(8), proof Part 3, printed138--139.
Both graph comparisons are literal: selected original bonds to the actual
all-line prefix, and that prefix's lines to the SAME original selected
line graph. Component subgraphs are compared before circuit rank is used.
Every original line remains present. Positive rank supplies an actual
incident selected atom; no anchor is chosen on an atom-free line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

private def c2634_inducedComponentIso (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (anchor : M.AtomIn A) :
    FiniteUndirectedMultigraphIso
      (M.inducedBondMultigraph orientation (M.connectedComponentAtomsAt A anchor))
      ((M.inducedBondMultigraph orientation A).componentSubgraph
        ((M.inducedBondMultigraph orientation A).componentOf anchor)) := by
  classical
  let G := M.inducedBondMultigraph orientation A
  let D := M.connectedComponentAtomsAt A anchor
  let owner := G.componentOf anchor
  have subset : D ⊆ A := M.connectedComponentAtomsAt_subset A anchor
  have inComponent (atom : M.AtomIn D) :
      G.componentOf ⟨atom.1, subset atom.2⟩ = owner := by
    obtain ⟨member, same⟩ := (M.mem_connectedComponentAtomsAt A anchor atom.1).mp atom.2
    exact (G.componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr same.symm)
  have inAtoms (atom : M.AtomIn A) (belongs : G.componentOf atom = owner) : atom.1 ∈ D := by
    apply (M.mem_connectedComponentAtomsAt A anchor atom.1).mpr
    exact ⟨atom.2, (M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mp
      ((G.componentOf_eq_iff _ _).mp belongs.symm)⟩
  let vertices : M.AtomIn D ≃ G.ComponentVertex owner := {
    toFun := fun atom => ⟨⟨atom.1, subset atom.2⟩, inComponent atom⟩
    invFun := fun atom => ⟨atom.1.1, inAtoms atom.1 atom.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let includeBond (bond : M.BondIn orientation D) : M.BondIn orientation A :=
    ⟨bond.1, (M.mem_bondsWithin orientation A bond.1).mpr
      ⟨subset ((M.mem_bondsWithin orientation D bond.1).mp bond.2).1,
        subset ((M.mem_bondsWithin orientation D bond.1).mp bond.2).2⟩⟩
  have edgeIn (bond : M.BondIn orientation D) : G.EdgeInComponent owner (includeBond bond) := by
    intro atom member
    change atom ∈ Sym2.mk _ _ at member
    rcases Sym2.mem_iff.mp member with rfl | rfl
    · exact inComponent ⟨orientation.parentAtom bond.1,
        ((M.mem_bondsWithin orientation D bond.1).mp bond.2).1⟩
    · exact inComponent ⟨orientation.childAtom bond.1,
        ((M.mem_bondsWithin orientation D bond.1).mp bond.2).2⟩
  have endpointIn (bond : G.ComponentEdge owner) :
      orientation.parentAtom bond.1.1 ∈ D ∧ orientation.childAtom bond.1.1 ∈ D := by
    have member := (M.mem_bondsWithin orientation A bond.1.1).mp bond.1.2
    constructor
    · exact inAtoms ⟨_, member.1⟩ (bond.2 _ (Sym2.mem_mk_left _ _))
    · exact inAtoms ⟨_, member.2⟩ (bond.2 _ (Sym2.mem_mk_right _ _))
  let edges : M.BondIn orientation D ≃ G.ComponentEdge owner := {
    toFun := fun bond => ⟨includeBond bond, edgeIn bond⟩
    invFun := fun bond => ⟨bond.1.1,
      (M.mem_bondsWithin orientation D bond.1.1).mpr (endpointIn bond)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine { vertexEquiv := vertices, edgeEquiv := edges, endpoints_map := ?_ }
  intro bond
  change Sym2.map (G.toComponentVertex owner)
      (Sym2.mk
        ⟨orientation.parentAtom bond.1,
          subset ((M.mem_bondsWithin orientation D bond.1).mp bond.2).1⟩
        ⟨orientation.childAtom bond.1,
          subset ((M.mem_bondsWithin orientation D bond.1).mp bond.2).2⟩) =
    Sym2.map vertices (Sym2.mk
      ⟨orientation.parentAtom bond.1, ((M.mem_bondsWithin orientation D bond.1).mp bond.2).1⟩
      ⟨orientation.childAtom bond.1, ((M.mem_bondsWithin orientation D bond.1).mp bond.2).2⟩)
  rw [Sym2.map_mk, Sym2.map_mk,
    G.toComponentVertex_of_mem (inComponent
      ⟨orientation.parentAtom bond.1, ((M.mem_bondsWithin orientation D bond.1).mp bond.2).1⟩),
    G.toComponentVertex_of_mem (inComponent
      ⟨orientation.childAtom bond.1, ((M.mem_bondsWithin orientation D bond.1).mp bond.2).2⟩)]
  rfl

private theorem c2634_component_rank (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (anchor : M.AtomIn A) :
    ((M.inducedBondMultigraph orientation A).componentSubgraph
      ((M.inducedBondMultigraph orientation A).componentOf anchor)).circuitRank =
      M.recollisionNumber orientation (M.connectedComponentAtomsAt A anchor) :=
  (c2634_inducedComponentIso M orientation A anchor).circuitRank_eq.symm.trans
    (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber orientation _)

private def c2634_univBondIso (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :
    FiniteUndirectedMultigraphIso (M.inducedBondMultigraph orientation Finset.univ)
      (M.atomBondMultigraph orientation) := by
  classical
  let vertices : M.AtomIn Finset.univ ≃ M.Atom := {
    toFun := Subtype.val
    invFun := fun atom => ⟨atom, Finset.mem_univ atom⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let edges : M.BondIn orientation Finset.univ ≃ M.BondEdge := {
    toFun := Subtype.val
    invFun := fun bond => ⟨bond, (M.mem_bondsWithin orientation Finset.univ bond).mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine { vertexEquiv := vertices, edgeEquiv := edges, endpoints_map := ?_ }
  intro bond
  rfl

private theorem c2634_atom_owner_eq_line_owner (data : MoleculeData)
    (wf : data.WellFormed) (atom : data.incidence.Atom) (line : data.incidence.Line)
    (onLine : data.incidence.AtomOnLine atom line) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom =
      data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line := by
  obtain ⟨port, atAtom, owner⟩ := onLine
  have incidence : data.incidence.EdgeAtAtomOnSide atom
      (data.incidence.portSide port) (data.incidence.portEdge port) :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, atAtom, rfl, rfl⟩
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts atom _ _ incidence).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        wf.linePathWellFormed line _ owner)

private theorem c2634_atom_component_rank_eq_line_rank (data : MoleculeData)
    (wf : data.WellFormed) (atom : data.incidence.Atom) (line : data.incidence.Line)
    (onLine : data.incidence.AtomOnLine atom line) :
    ((data.incidence.atomBondMultigraph wf.bondOrientation).componentSubgraph
      ((data.incidence.atomBondMultigraph wf.bondOrientation).componentOf atom)).circuitRank =
    ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).componentSubgraph
      ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).componentOf line)).circuitRank := by
  classical
  let anchor : data.incidence.AtomIn Finset.univ := ⟨atom, Finset.mem_univ atom⟩
  have componentAtoms : data.incidence.connectedComponentAtomsAt Finset.univ anchor =
      data.incidence.moleculeComponentAtoms
        (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line) := by
    rw [← c2634_atom_owner_eq_line_owner data wf atom line onLine,
      ← wf.def128CompOf_univ_eq_moleculeComponentAtoms atom]
    ext other
    rw [data.incidence.mem_connectedComponentAtomsAt, data.incidence.def128_mem_compOf]
    constructor
    · rintro ⟨member, same⟩
      exact ⟨member, Finset.mem_univ atom, same.symm⟩
    · rintro ⟨member, _, same⟩
      exact ⟨member, same.symm⟩
  have univRank :=
    (c2634_univBondIso data.incidence wf.bondOrientation).componentSubgraph_circuitRank_eq
      ((data.incidence.inducedBondMultigraph wf.bondOrientation Finset.univ).componentOf anchor)
  have bondRank :
      ((data.incidence.atomBondMultigraph wf.bondOrientation).componentSubgraph
        ((data.incidence.atomBondMultigraph wf.bondOrientation).componentOf atom)).circuitRank =
      data.incidence.recollisionNumber wf.bondOrientation
        (data.incidence.connectedComponentAtomsAt Finset.univ anchor) :=
    univRank.symm.trans (c2634_component_rank data.incidence wf.bondOrientation Finset.univ anchor)
  rw [componentAtoms] at bondRank
  exact bondRank.trans
    (wf.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank line)

private theorem c2634_closed (data : MoleculeData) (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds)
    {ancestor descendant : data.incidence.Atom}
    (member : ancestor ∈ data.layers.regularClosedPrefixAtoms upper)
    (related : data.incidence.IsDescendant descendant ancestor) :
    descendant ∈ data.layers.regularClosedPrefixAtoms upper := by
  rcases (data.incidence.isDescendant_iff_eq_or_precedes descendant ancestor).mp related with
      rfl | strict
  · exact member
  · exact (data.layers.mem_regularClosedPrefixAtoms upper descendant).mpr
      ((wf.layerWellFormed.atomLayer_le_of_precedes strict).trans
        ((data.layers.mem_regularClosedPrefixAtoms upper ancestor).mp member))

private theorem c2634_anchor_rho_eq_line_rank (data : MoleculeData)
    (wf : data.WellFormed) (upper : AtomLayer data.layers.bounds)
    (anchor : data.incidence.AtomIn (data.layers.regularClosedPrefixAtoms upper))
    (line : data.incidence.Line) (onLine : data.incidence.AtomOnLine anchor.1 line) :
    data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.connectedComponentAtomsAt (data.layers.regularClosedPrefixAtoms upper) anchor) =
    (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)).componentSubgraph
        (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
          (data.layers.regularClosedPrefixAtoms upper)).componentOf line)).circuitRank := by
  let selected := data.layers.regularClosedPrefixAtoms upper
  have closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected :=
    c2634_closed data wf upper
  let partData := data.allLineAtomPrefixOriginalBoundsMolecule wf selected closed
  let partWF := data.allLineAtomPrefixOriginalBoundsMolecule_wellFormed wf selected closed
  let named := data.allLineAtomPrefixAtomEquivIdentity selected anchor
  have namedOn : partData.incidence.AtomOnLine named line :=
    (data.allLineAtomPrefixRawIncidence_atomOnLine_naming_iff selected anchor line).mpr onLine
  let bondIso := data.allLineAtomPrefixAtomBondGraphIso wf selected closed
  let lineIso := data.allLineAtomPrefixLineGraphIso wf selected closed
  have bondRank := bondIso.componentSubgraph_circuitRank_eq
    ((data.incidence.inducedBondMultigraph wf.bondOrientation selected).componentOf anchor)
  have lineRank := lineIso.componentSubgraph_circuitRank_eq
    ((partData.incidence.lineCollisionGraph partWF.atomsHaveTwoBottomPorts).componentOf line)
  calc
    _ = ((data.incidence.inducedBondMultigraph wf.bondOrientation selected).componentSubgraph
        ((data.incidence.inducedBondMultigraph wf.bondOrientation selected).componentOf anchor)).circuitRank :=
      (c2634_component_rank data.incidence wf.bondOrientation selected anchor).symm
    _ = ((partData.incidence.atomBondMultigraph partWF.bondOrientation).componentSubgraph
        ((partData.incidence.atomBondMultigraph partWF.bondOrientation).componentOf named)).circuitRank :=
      bondRank
    _ = ((partData.incidence.lineCollisionGraph partWF.atomsHaveTwoBottomPorts).componentSubgraph
        ((partData.incidence.lineCollisionGraph partWF.atomsHaveTwoBottomPorts).componentOf line)).circuitRank :=
      c2634_atom_component_rank_eq_line_rank partData partWF named line namedOn
    _ = _ := lineRank

namespace MoleculeData

/-- Definition 3.19's actual cycle connection in the closed physical prefix
is positive circuit rank in the PARTICULAR component of that SAME line.
Every original line is retained; positive rank supplies its actual atom
witness, so atom-free components are covered without an extra premise. -/
theorem closedPrefix_lineConnectedToCycleWithin_iff_componentRank_pos
    (data : MoleculeData) (wf : data.WellFormed) (upper : AtomLayer data.layers.bounds)
    (line : data.incidence.Line) :
    data.incidence.LineConnectedToCycleWithin wf.bondOrientation
        (data.layers.regularClosedPrefixAtoms upper) line ↔
      0 < (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
        (data.layers.regularClosedPrefixAtoms upper)).componentSubgraph
          (((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
            (data.layers.regularClosedPrefixAtoms upper)).componentOf line)).circuitRank := by
  classical
  constructor
  · rintro ⟨anchor, onLine, positive⟩
    change 0 < data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.connectedComponentAtomsAt (data.layers.regularClosedPrefixAtoms upper) anchor)
      at positive
    rwa [c2634_anchor_rho_eq_line_rank data wf upper anchor line onLine] at positive
  · intro positive
    let G := (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
      (data.layers.regularClosedPrefixAtoms upper)
    have edgeCount : 0 < Fintype.card (G.ComponentEdge (G.componentOf line)) := by
      have bound := (G.componentSubgraph (G.componentOf line)).circuitRank_le_card_edge
      have castPositive : (0 : ℤ) < (Fintype.card (G.ComponentEdge (G.componentOf line)) : ℤ) :=
        lt_of_lt_of_le positive bound
      exact_mod_cast castPositive
    obtain ⟨edge⟩ := Fintype.card_pos_iff.mp edgeCount
    obtain ⟨first, second, endpoints⟩ := G.exists_endpoint_pair edge.1
    have firstMember : first ∈ G.endpoints edge.1 := by
      rw [endpoints]
      exact Sym2.mem_mk_left _ _
    have firstOn : data.incidence.AtomOnLine edge.1.1 first :=
      (data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts edge.1.1 first).mp firstMember
    have same : G.SameComponent line first :=
      (G.componentOf_eq_iff _ _).mp (edge.2 first firstMember).symm
    have intersects : data.incidence.LineIntersectsAtomSet
        (data.layers.regularClosedPrefixAtoms upper) line := by
      rcases (data.closedPrefixLineGraph_sameComponent_iff wf upper line first).mp same with
          equal | connected
      · exact ⟨edge.1.1, edge.1.2, equal.symm ▸ firstOn⟩
      · exact RawIncidence.LinesConnectedVia.first_intersects data.incidence _ connected
    obtain ⟨atom, member, onLine⟩ := intersects
    refine ⟨⟨atom, member⟩, onLine, ?_⟩
    change 0 < data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.connectedComponentAtomsAt (data.layers.regularClosedPrefixAtoms upper)
        ⟨atom, member⟩)
    rwa [c2634_anchor_rho_eq_line_rank data wf upper ⟨atom, member⟩ line onLine]

end MoleculeData
end
end Boltzmann.Molecule
