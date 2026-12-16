module

public import Boltzmann.Estimates.Prop129WholeLineGraphCycles

/-!
# Exact component graph readers for Definition 3.19

The original connected-component atom set and the component subgraph of
the original induced bond graph have equivalent vertex and bond carriers.
This gives a componentwise rank identity, including parallel bonds, and
reads the original line-cycle predicate at the SAME incident atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- The bond graph on the original component atom set is exactly the
component subgraph of the original induced graph, through literal IDs. -/
noncomputable def q129ComponentAtomsBondGraphIso (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) (anchor : M.AtomIn A) :
    FiniteUndirectedMultigraphIso
      (M.inducedBondMultigraph orientation (M.connectedComponentAtomsAt A anchor))
      ((M.inducedBondMultigraph orientation A).componentSubgraph
        ((M.inducedBondMultigraph orientation A).componentOf anchor)) := by
  let G := M.inducedBondMultigraph orientation A
  let D := M.connectedComponentAtomsAt A anchor
  let component := G.componentOf anchor
  have subset : D ⊆ A := M.connectedComponentAtomsAt_subset A anchor
  have owner (atom : M.AtomIn A) : G.componentOf atom = component ↔ atom.val ∈ D := by
    rw [G.componentOf_eq_iff, M.mem_connectedComponentAtomsAt]
    constructor
    · intro connected
      exact ⟨atom.property, (M.inducedBondMultigraph_sameComponent_iff orientation A anchor atom).mp
        (Relation.EqvGen.symm _ _ connected)⟩
    · rintro ⟨_, connected⟩
      exact (M.inducedBondMultigraph_sameComponent_iff orientation A atom anchor).mpr
        (Relation.EqvGen.symm _ _ connected)
  let vertices : M.AtomIn D ≃ G.ComponentVertex component := {
    toFun := fun atom => ⟨⟨atom.val, subset atom.property⟩, (owner _).mpr atom.property⟩
    invFun := fun atom => ⟨atom.val.val, (owner atom.val).mp atom.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  have bondInside (bond : M.BondIn orientation D) : bond.val ∈ M.bondsWithin orientation A :=
    (M.mem_bondsWithin orientation A bond.val).mpr
      ⟨subset ((M.mem_bondsWithin orientation D bond.val).mp bond.property).1,
        subset ((M.mem_bondsWithin orientation D bond.val).mp bond.property).2⟩
  have bondOwner (bond : M.BondIn orientation D) :
      G.EdgeInComponent component ⟨bond.val, bondInside bond⟩ := by
    intro atom endpoint
    change atom ∈ Sym2.mk _ _ at endpoint
    rcases Sym2.mem_iff.mp endpoint with rfl | rfl
    · exact (owner _).mpr ((M.mem_bondsWithin orientation D bond.val).mp bond.property).1
    · exact (owner _).mpr ((M.mem_bondsWithin orientation D bond.val).mp bond.property).2
  have originalInside (bond : G.ComponentEdge component) :
      bond.val.val ∈ M.bondsWithin orientation D := by
    apply (M.mem_bondsWithin orientation D bond.val.val).mpr
    constructor
    · apply (owner ⟨orientation.parentAtom bond.val.val,
        ((M.mem_bondsWithin orientation A bond.val.val).mp bond.val.property).1⟩).mp
      exact bond.property _ (Sym2.mem_mk_left _ _)
    · apply (owner ⟨orientation.childAtom bond.val.val,
        ((M.mem_bondsWithin orientation A bond.val.val).mp bond.val.property).2⟩).mp
      exact bond.property _ (Sym2.mem_mk_right _ _)
  let edges : M.BondIn orientation D ≃ G.ComponentEdge component := {
    toFun := fun bond => ⟨⟨bond.val, bondInside bond⟩, bondOwner bond⟩
    invFun := fun bond => ⟨bond.val.val, originalInside bond⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  refine { vertexEquiv := vertices, edgeEquiv := edges, endpoints_map := ?_ }
  intro bond
  have parent := ((M.mem_bondsWithin orientation D bond.val).mp bond.property).1
  have child := ((M.mem_bondsWithin orientation D bond.val).mp bond.property).2
  change Sym2.map (G.toComponentVertex component)
      (Sym2.mk ⟨orientation.parentAtom bond.val, subset parent⟩
        ⟨orientation.childAtom bond.val, subset child⟩) =
    Sym2.map vertices
      (Sym2.mk ⟨orientation.parentAtom bond.val, parent⟩ ⟨orientation.childAtom bond.val, child⟩)
  rw [Sym2.map_mk, Sym2.map_mk,
    G.toComponentVertex_of_mem ((owner _).mpr parent),
    G.toComponentVertex_of_mem ((owner _).mpr child)]
  rfl

/-- Definition 3.19 is exactly positive rank at an actual incident anchor
of the same original induced bond graph. No global rank subtraction occurs. -/
theorem q129_line_cycle_iff_bond_component_rank (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) (line : M.Line) :
    M.LineConnectedToCycleWithin orientation A line ↔
      ∃ anchor : M.AtomIn A, M.AtomOnLine anchor.val line ∧
        0 < ((M.inducedBondMultigraph orientation A).componentSubgraph
          ((M.inducedBondMultigraph orientation A).componentOf anchor)).circuitRank := by
  have rank (anchor : M.AtomIn A) :
      M.recollisionNumber orientation (M.connectedComponentAtomsAt A anchor) =
        ((M.inducedBondMultigraph orientation A).componentSubgraph
          ((M.inducedBondMultigraph orientation A).componentOf anchor)).circuitRank :=
    (M.inducedBondMultigraph_circuitRank_eq_recollisionNumber orientation _).symm.trans
      (q129ComponentAtomsBondGraphIso M orientation A anchor).circuitRank_eq
  constructor
  · rintro ⟨anchor, onLine, positive⟩
    refine ⟨anchor, onLine, ?_⟩
    change 0 < M.recollisionNumber orientation (M.connectedComponentAtomsAt A anchor) at positive
    rwa [rank] at positive
  · rintro ⟨anchor, onLine, positive⟩
    refine ⟨anchor, onLine, ?_⟩
    change 0 < M.recollisionNumber orientation (M.connectedComponentAtomsAt A anchor)
    rwa [rank]

/-- Removing only the universal subtype wrappers identifies the full
induced bond graph with the actual whole atom/bond graph. -/
noncomputable def q129WholeBondGraphIso (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :
    FiniteUndirectedMultigraphIso (M.inducedBondMultigraph orientation Finset.univ)
      (M.atomBondMultigraph orientation) where
  vertexEquiv := {
    toFun := Subtype.val
    invFun := fun atom => ⟨atom, Finset.mem_univ _⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl }
  edgeEquiv := {
    toFun := Subtype.val
    invFun := fun bond => ⟨bond, (M.mem_bondsWithin orientation Finset.univ bond).mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => rfl }
  endpoints_map := fun _ => rfl

end Boltzmann.HardSphere
