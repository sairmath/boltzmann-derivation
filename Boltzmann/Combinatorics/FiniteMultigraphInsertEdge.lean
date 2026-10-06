module

public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# Inserting one literal edge into a finite undirected multigraph

This file gives the carrier-exact one-edge extension used by iterated
O-creation.  Existing edge identities are retained under `some`; `none` is
the new edge.  The construction does not discard loops or identify parallel
edges.
-/

@[expose] public section

namespace Boltzmann.Combinatorics

universe u v

namespace FiniteUndirectedMultigraph

variable {Vertex : Type u} {Edge : Type v}
  [Fintype Vertex] [Fintype Edge]

noncomputable section

/-- Adjoin one literal edge with the displayed unordered endpoints. -/
def insertEdge (graph : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) :
    FiniteUndirectedMultigraph Vertex (Option Edge) where
  endpoints
    | none => Sym2.mk first second
    | some edge => graph.endpoints edge

@[simp]
theorem insertEdge_endpoints_none
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) :
    (graph.insertEdge first second).endpoints none =
      Sym2.mk first second :=
  rfl

@[simp]
theorem insertEdge_endpoints_some
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) (edge : Edge) :
    (graph.insertEdge first second).endpoints (some edge) =
      graph.endpoints edge :=
  rfl

/-- The newly adjoined edge has exactly the requested endpoint pair. -/
@[simp]
theorem insertEdge_connects_none
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) :
    (graph.insertEdge first second).Connects none first second :=
  rfl

/-- Every old edge retains its exact endpoint pair. -/
@[simp]
theorem insertEdge_connects_some_iff
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond : Vertex)
    (edge : Edge) (first second : Vertex) :
    (graph.insertEdge insertedFirst insertedSecond).Connects
        (some edge) first second ↔
      graph.Connects edge first second :=
  Iff.rfl

/-- Every old adjacency remains an adjacency after insertion. -/
theorem adjacent_insertEdge_of_adjacent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond : Vertex)
    {first second : Vertex} (hadjacent : graph.Adjacent first second) :
    (graph.insertEdge insertedFirst insertedSecond).Adjacent first second := by
  rcases hadjacent with ⟨edge, hconnects⟩
  exact ⟨some edge, hconnects⟩

/-- The endpoints of the inserted edge are adjacent in the extended graph. -/
theorem adjacent_insertEdge_endpoints
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) :
    (graph.insertEdge first second).Adjacent first second :=
  ⟨none, rfl⟩

/-- Exact adjacency classification after one insertion. -/
theorem adjacent_insertEdge_iff
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond first second : Vertex) :
    (graph.insertEdge insertedFirst insertedSecond).Adjacent first second ↔
      graph.Adjacent first second ∨
        Sym2.mk insertedFirst insertedSecond = Sym2.mk first second := by
  constructor
  · rintro ⟨edge, hconnects⟩
    cases edge with
    | none => exact Or.inr hconnects
    | some edge => exact Or.inl ⟨edge, hconnects⟩
  · rintro (hadjacent | hinserted)
    · exact graph.adjacent_insertEdge_of_adjacent
        insertedFirst insertedSecond hadjacent
    · exact ⟨none, hinserted⟩

/-- Existing connectedness is preserved by one edge insertion. -/
theorem sameComponent_insertEdge_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond : Vertex)
    {first second : Vertex} (hsame : graph.SameComponent first second) :
    (graph.insertEdge insertedFirst insertedSecond).SameComponent
      first second := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        (graph.adjacent_insertEdge_of_adjacent
          insertedFirst insertedSecond hadjacent)
  | refl vertex => exact Relation.EqvGen.refl vertex
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- The insertion connects its two displayed endpoint components. -/
theorem sameComponent_insertEdge_endpoints
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (first second : Vertex) :
    (graph.insertEdge first second).SameComponent first second :=
  Relation.EqvGen.rel _ _ (graph.adjacent_insertEdge_endpoints first second)

/-- Exact connectedness classification after joining two components by one
literal edge.  The last two disjuncts are the two orientations of a path
which uses the inserted edge. -/
theorem sameComponent_insertEdge_iff
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond first second : Vertex) :
    (graph.insertEdge insertedFirst insertedSecond).SameComponent
        first second ↔
      graph.SameComponent first second ∨
        (graph.SameComponent first insertedFirst ∧
          graph.SameComponent insertedSecond second) ∨
        (graph.SameComponent first insertedSecond ∧
          graph.SameComponent insertedFirst second) := by
  constructor
  · intro hsame
    induction hsame with
    | rel first second hadjacent =>
        rcases (graph.adjacent_insertEdge_iff insertedFirst insertedSecond
          first second).mp hadjacent with hold | hinserted
        · exact Or.inl (Relation.EqvGen.rel _ _ hold)
        · rcases Sym2.eq_iff.mp hinserted with hdirect | hreverse
          · rcases hdirect with ⟨rfl, rfl⟩
            exact Or.inr (Or.inl
              ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
          · rcases hreverse with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr
              ⟨Relation.EqvGen.refl _, Relation.EqvGen.refl _⟩)
    | refl vertex => exact Or.inl (Relation.EqvGen.refl vertex)
    | symm first second _ ih =>
        rcases ih with hold | hdirect | hreverse
        · exact Or.inl (Relation.EqvGen.symm _ _ hold)
        · exact Or.inr (Or.inr
            ⟨Relation.EqvGen.symm _ _ hdirect.2,
              Relation.EqvGen.symm _ _ hdirect.1⟩)
        · exact Or.inr (Or.inl
            ⟨Relation.EqvGen.symm _ _ hreverse.2,
              Relation.EqvGen.symm _ _ hreverse.1⟩)
    | trans first middle second _ _ ihFirst ihSecond =>
        rcases ihFirst with hFirstOld | hFirstDirect | hFirstReverse
        · rcases ihSecond with hSecondOld | hSecondDirect |
              hSecondReverse
          · exact Or.inl
              (Relation.EqvGen.trans _ _ _ hFirstOld hSecondOld)
          · exact Or.inr (Or.inl
              ⟨Relation.EqvGen.trans _ _ _ hFirstOld hSecondDirect.1,
                hSecondDirect.2⟩)
          · exact Or.inr (Or.inr
              ⟨Relation.EqvGen.trans _ _ _ hFirstOld hSecondReverse.1,
                hSecondReverse.2⟩)
        · rcases ihSecond with hSecondOld | hSecondDirect |
              hSecondReverse
          · exact Or.inr (Or.inl
              ⟨hFirstDirect.1,
                Relation.EqvGen.trans _ _ _ hFirstDirect.2 hSecondOld⟩)
          · exact Or.inl
              (Relation.EqvGen.trans _ _ _ hFirstDirect.1
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _
                    (Relation.EqvGen.trans _ _ _
                      hFirstDirect.2 hSecondDirect.1))
                  hSecondDirect.2))
          · exact Or.inl
              (Relation.EqvGen.trans _ _ _ hFirstDirect.1
                hSecondReverse.2)
        · rcases ihSecond with hSecondOld | hSecondDirect |
              hSecondReverse
          · exact Or.inr (Or.inr
              ⟨hFirstReverse.1,
                Relation.EqvGen.trans _ _ _ hFirstReverse.2 hSecondOld⟩)
          · exact Or.inl
              (Relation.EqvGen.trans _ _ _ hFirstReverse.1
                hSecondDirect.2)
          · exact Or.inl
              (Relation.EqvGen.trans _ _ _ hFirstReverse.1
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.symm _ _
                    (Relation.EqvGen.trans _ _ _
                      hFirstReverse.2 hSecondReverse.1))
                  hSecondReverse.2))
  · rintro (hold | hdirect | hreverse)
    · exact graph.sameComponent_insertEdge_of_sameComponent
        insertedFirst insertedSecond hold
    · exact Relation.EqvGen.trans _ _ _
        (graph.sameComponent_insertEdge_of_sameComponent
          insertedFirst insertedSecond hdirect.1)
        (Relation.EqvGen.trans _ _ _
          (graph.sameComponent_insertEdge_endpoints
            insertedFirst insertedSecond)
          (graph.sameComponent_insertEdge_of_sameComponent
            insertedFirst insertedSecond hdirect.2))
    · exact Relation.EqvGen.trans _ _ _
        (graph.sameComponent_insertEdge_of_sameComponent
          insertedFirst insertedSecond hreverse.1)
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _
            (graph.sameComponent_insertEdge_endpoints
              insertedFirst insertedSecond))
          (graph.sameComponent_insertEdge_of_sameComponent
            insertedFirst insertedSecond hreverse.2))

/-- The canonical map from old connected components to components after one
edge insertion. -/
def componentMapInsertEdge
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond : Vertex) :
    graph.Component →
      (graph.insertEdge insertedFirst insertedSecond).Component :=
  Quotient.map id fun _ _ hsame =>
    graph.sameComponent_insertEdge_of_sameComponent
      insertedFirst insertedSecond hsame

@[simp]
theorem componentMapInsertEdge_componentOf
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond vertex : Vertex) :
    graph.componentMapInsertEdge insertedFirst insertedSecond
        (graph.componentOf vertex) =
      (graph.insertEdge insertedFirst insertedSecond).componentOf vertex :=
  rfl

/-- The component map identifies exactly the two endpoint components and no
other distinct pair. -/
theorem componentMapInsertEdge_eq_iff
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond : Vertex)
    (first second : graph.Component) :
    graph.componentMapInsertEdge insertedFirst insertedSecond first =
        graph.componentMapInsertEdge insertedFirst insertedSecond second ↔
      first = second ∨
        (first = graph.componentOf insertedFirst ∧
          second = graph.componentOf insertedSecond) ∨
        (first = graph.componentOf insertedSecond ∧
          second = graph.componentOf insertedFirst) := by
  refine Quotient.inductionOn first ?_
  intro firstVertex
  refine Quotient.inductionOn second ?_
  intro secondVertex
  change (graph.insertEdge insertedFirst insertedSecond).componentOf
      firstVertex =
        (graph.insertEdge insertedFirst insertedSecond).componentOf
          secondVertex ↔ _
  rw [(graph.insertEdge insertedFirst insertedSecond).componentOf_eq_iff,
    graph.sameComponent_insertEdge_iff insertedFirst insertedSecond]
  constructor
  · rintro (hold | hdirect | hreverse)
    · exact Or.inl
        ((graph.componentOf_eq_iff firstVertex secondVertex).2 hold)
    · exact Or.inr (Or.inl
        ⟨(graph.componentOf_eq_iff firstVertex insertedFirst).2 hdirect.1,
          ((graph.componentOf_eq_iff insertedSecond secondVertex).2
            hdirect.2).symm⟩)
    · exact Or.inr (Or.inr
        ⟨(graph.componentOf_eq_iff firstVertex insertedSecond).2 hreverse.1,
          ((graph.componentOf_eq_iff insertedFirst secondVertex).2
            hreverse.2).symm⟩)
  · rintro (hold | hdirect | hreverse)
    · exact Or.inl
        ((graph.componentOf_eq_iff firstVertex secondVertex).1 hold)
    · exact Or.inr (Or.inl
        ⟨(graph.componentOf_eq_iff firstVertex insertedFirst).1 hdirect.1,
          (graph.componentOf_eq_iff insertedSecond secondVertex).1
            hdirect.2.symm⟩)
    · exact Or.inr (Or.inr
        ⟨(graph.componentOf_eq_iff firstVertex insertedSecond).1 hreverse.1,
          (graph.componentOf_eq_iff insertedFirst secondVertex).1
            hreverse.2.symm⟩)

/-- Inserting an edge inside one existing component does not change the
connectedness relation. -/
theorem sameComponent_insertEdge_iff_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : graph.SameComponent insertedFirst insertedSecond)
    (first second : Vertex) :
    (graph.insertEdge insertedFirst insertedSecond).SameComponent
        first second ↔
      graph.SameComponent first second := by
  rw [graph.sameComponent_insertEdge_iff
    insertedFirst insertedSecond first second]
  constructor
  · rintro (hold | hdirect | hreverse)
    · exact hold
    · exact Relation.EqvGen.trans _ _ _ hdirect.1
        (Relation.EqvGen.trans _ _ _ hendpoints hdirect.2)
    · exact Relation.EqvGen.trans _ _ _ hreverse.1
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ hendpoints) hreverse.2)
  · exact Or.inl

/-- If the new edge stays inside one old component, the old and new
component quotient carriers are canonically equivalent. -/
def componentEquivInsertEdgeOfSameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : graph.SameComponent insertedFirst insertedSecond) :
    graph.Component ≃
      (graph.insertEdge insertedFirst insertedSecond).Component where
  toFun := Quotient.map id fun _ _ hsame =>
    graph.sameComponent_insertEdge_of_sameComponent
      insertedFirst insertedSecond hsame
  invFun := Quotient.map id fun _ _ hsame =>
    (graph.sameComponent_insertEdge_iff_of_sameComponent
      hendpoints _ _).mp hsame
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro vertex
    rfl
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro vertex
    rfl

/-- Inserting an edge inside one component leaves the number of components
unchanged. -/
theorem card_component_insertEdge_eq_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : graph.SameComponent insertedFirst insertedSecond) :
    Fintype.card (graph.insertEdge insertedFirst insertedSecond).Component =
      Fintype.card graph.Component :=
  (Fintype.card_congr
    (graph.componentEquivInsertEdgeOfSameComponent hendpoints)).symm

/-- Inserting a redundant edge increases circuit rank by exactly one. -/
theorem circuitRank_insertEdge_eq_add_one_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : graph.SameComponent insertedFirst insertedSecond) :
    (graph.insertEdge insertedFirst insertedSecond).circuitRank =
      graph.circuitRank + 1 := by
  unfold circuitRank
  rw [Fintype.card_option,
    graph.card_component_insertEdge_eq_of_sameComponent hendpoints]
  push_cast
  omega

/-- A loop or any edge redundant within an existing component prevents the
extended literal multigraph from being a forest. -/
theorem not_isForest_insertEdge_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : graph.SameComponent insertedFirst insertedSecond) :
    ¬ (graph.insertEdge insertedFirst insertedSecond).IsForest := by
  intro hforest
  have hzero :
      (graph.insertEdge insertedFirst insertedSecond).circuitRank = 0 :=
    ((graph.insertEdge insertedFirst insertedSecond)
      |>.circuitRank_eq_zero_iff_isForest).2 hforest
  rw [graph.circuitRank_insertEdge_eq_add_one_of_sameComponent
    hendpoints] at hzero
  have hnonnegative := graph.circuitRank_nonneg
  omega

/-- When the endpoint components are distinct, deleting the second endpoint
component from the old quotient leaves a carrier equivalent to the new
component quotient.  The missing old component is precisely the one merged
into the first endpoint component. -/
def componentEquivInsertEdgeOfNotSameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : ¬ graph.SameComponent insertedFirst insertedSecond) :
    {component : graph.Component //
      component ≠ graph.componentOf insertedSecond} ≃
      (graph.insertEdge insertedFirst insertedSecond).Component := by
  let componentMap : graph.Component →
      (graph.insertEdge insertedFirst insertedSecond).Component :=
    graph.componentMapInsertEdge insertedFirst insertedSecond
  have hcomponentNe : graph.componentOf insertedFirst ≠
      graph.componentOf insertedSecond := by
    intro heq
    exact hendpoints
      ((graph.componentOf_eq_iff insertedFirst insertedSecond).1 heq)
  apply Equiv.ofBijective
    (fun component : {component : graph.Component //
        component ≠ graph.componentOf insertedSecond} =>
      componentMap component.1)
  constructor
  · intro first second hmap
    apply Subtype.ext
    rcases (graph.componentMapInsertEdge_eq_iff
      insertedFirst insertedSecond first.1 second.1).1 hmap with
      heq | hdirect | hreverse
    · exact heq
    · exact False.elim (second.2 hdirect.2)
    · exact False.elim (first.2 hreverse.1)
  · intro targetComponent
    let extended := graph.insertEdge insertedFirst insertedSecond
    let vertex := extended.componentRepresentative targetComponent
    let sourceComponent := graph.componentOf vertex
    have hsourceMap : componentMap sourceComponent = targetComponent := by
      change (graph.insertEdge insertedFirst insertedSecond).componentOf
          vertex = targetComponent
      exact Quotient.out_eq targetComponent
    by_cases hsecond :
        sourceComponent = graph.componentOf insertedSecond
    · refine ⟨⟨graph.componentOf insertedFirst, hcomponentNe⟩, ?_⟩
      change componentMap (graph.componentOf insertedFirst) = targetComponent
      calc
        componentMap (graph.componentOf insertedFirst) =
            componentMap (graph.componentOf insertedSecond) :=
          (graph.componentMapInsertEdge_eq_iff
            insertedFirst insertedSecond _ _).2
            (Or.inr (Or.inl ⟨rfl, rfl⟩))
        _ = componentMap sourceComponent := congrArg componentMap hsecond.symm
        _ = targetComponent := hsourceMap
    · exact ⟨⟨sourceComponent, hsecond⟩, hsourceMap⟩

/-- Joining two distinct components reduces their number by exactly one. -/
theorem card_component_insertEdge_add_one_eq_of_not_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : ¬ graph.SameComponent insertedFirst insertedSecond) :
    Fintype.card
        (graph.insertEdge insertedFirst insertedSecond).Component + 1 =
      Fintype.card graph.Component := by
  classical
  let excluded := {component : graph.Component //
    component ≠ graph.componentOf insertedSecond}
  have hcardEquiv : Fintype.card excluded =
      Fintype.card
        (graph.insertEdge insertedFirst insertedSecond).Component :=
    Fintype.card_congr
      (graph.componentEquivInsertEdgeOfNotSameComponent hendpoints)
  have hcardExcluded : Fintype.card excluded =
      Fintype.card graph.Component - 1 := by
    simp [excluded]
  have hcardPositive : 0 < Fintype.card graph.Component :=
    Fintype.card_pos_iff.mpr
      ⟨graph.componentOf insertedFirst⟩
  omega

/-- Inserting an edge between two distinct components preserves circuit
rank: one edge and one component disappear from the Euler excess together. -/
theorem circuitRank_insertEdge_eq_of_not_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : ¬ graph.SameComponent insertedFirst insertedSecond) :
    (graph.insertEdge insertedFirst insertedSecond).circuitRank =
      graph.circuitRank := by
  have hcomponents :=
    graph.card_component_insertEdge_add_one_eq_of_not_sameComponent
      hendpoints
  unfold circuitRank
  rw [Fintype.card_option]
  push_cast
  omega

/-- Adding an edge between distinct components preserves and reflects the
literal forest predicate. -/
theorem isForest_insertEdge_iff_of_not_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    {insertedFirst insertedSecond : Vertex}
    (hendpoints : ¬ graph.SameComponent insertedFirst insertedSecond) :
    (graph.insertEdge insertedFirst insertedSecond).IsForest ↔
      graph.IsForest := by
  have hrank :=
    graph.circuitRank_insertEdge_eq_of_not_sameComponent hendpoints
  constructor
  · intro hforest
    apply graph.circuitRank_eq_zero_iff_isForest.mp
    rw [← hrank]
    exact ((graph.insertEdge insertedFirst insertedSecond).circuitRank_eq_zero_iff_isForest).2
      hforest
  · intro hforest
    apply ((graph.insertEdge insertedFirst insertedSecond).circuitRank_eq_zero_iff_isForest).1
    rw [hrank]
    exact graph.circuitRank_eq_zero_iff_isForest.mpr hforest

/-- Exact forest criterion for one literal edge insertion. -/
theorem isForest_insertEdge_iff
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (insertedFirst insertedSecond : Vertex) :
    (graph.insertEdge insertedFirst insertedSecond).IsForest ↔
      graph.IsForest ∧
        ¬ graph.SameComponent insertedFirst insertedSecond := by
  constructor
  · intro hforest
    have hnotSame :
        ¬ graph.SameComponent insertedFirst insertedSecond := by
      intro hsame
      exact graph.not_isForest_insertEdge_of_sameComponent hsame hforest
    exact ⟨(graph.isForest_insertEdge_iff_of_not_sameComponent
      hnotSame).1 hforest, hnotSame⟩
  · rintro ⟨hforest, hnotSame⟩
    exact (graph.isForest_insertEdge_iff_of_not_sameComponent
      hnotSame).2 hforest

/-- One literal insertion increases the edge-carrier cardinality by one. -/
theorem card_insertEdge_edge
    {Edge : Type v} [Fintype Edge] :
    Fintype.card (Option Edge) = Fintype.card Edge + 1 :=
  Fintype.card_option

end

end FiniteUndirectedMultigraph

end Boltzmann.Combinatorics
