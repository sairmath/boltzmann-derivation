module

public import Boltzmann.Molecule.Cutting.Section15BadPrefixGraph
public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration
public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs

/-!
# The first bad literal collision-word prefix

Source: Definitions 3.13 and 4.6 and Section 15's first-bad selection.
The word's edges are original list positions, including repeated pairs.
Appending its next pair is compared with literal edge insertion by an
actual isomorphism fixing every physical particle. Minimality is over
these exact prefixes, not an arbitrary rank sequence or selected source.

The input says that the original whole word violates a component cap.
This file does not infer that input from Definition 4.6 error membership,
nor construct a prescribed molecule reduction of the selected prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical Boltzmann.Combinatorics

/-- Appending a collision preserves all old edge positions and assigns
the new pair the unique last position; every particle vertex is fixed. -/
def section15WordAppendGraphIso {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    FiniteUndirectedMultigraphIso
      ((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2)
      (orderedPhysicalCollisionWordGraph (word ++ [pair])) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := (finSuccEquiv' (Fin.last word.length)).symm.trans
    (finCongr (by simp))
  endpoints_map edge := by
    cases edge with
    | none => simp [orderedPhysicalCollisionWordGraph, List.get_eq_getElem]
    | some index =>
      simp [orderedPhysicalCollisionWordGraph, List.get_eq_getElem, Fin.succAbove_last]

/-- The append graph isomorphism fixes the original physical labels. -/
theorem section15WordAppendGraphIso_vertexEquiv {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    (section15WordAppendGraphIso word pair).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The exact component rank at each unchanged physical particle agrees. -/
theorem section15WordAppendGraph_rank {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) (particle : Fin N) :
    let appended := orderedPhysicalCollisionWordGraph (word ++ [pair])
    let inserted := (orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2
    (appended.componentSubgraph (appended.componentOf particle)).circuitRank =
      (inserted.componentSubgraph (inserted.componentOf particle)).circuitRank := by
  have compared := (section15WordAppendGraphIso word pair).componentSubgraph_circuitRank_eq
    (((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2).componentOf particle)
  rw [(section15WordAppendGraphIso word pair).componentEquiv_componentOf] at compared
  exact compared.symm

/-- The exact component particle count at each unchanged label agrees. -/
theorem section15WordAppendGraph_size {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) (particle : Fin N) :
    let appended := orderedPhysicalCollisionWordGraph (word ++ [pair])
    let inserted := (orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2
    Fintype.card (appended.ComponentVertex (appended.componentOf particle)) =
      Fintype.card (inserted.ComponentVertex (inserted.componentOf particle)) := by
  have compared := Fintype.card_congr
    ((section15WordAppendGraphIso word pair).componentSubgraphVertexEquiv
      (((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2).componentOf particle))
  rw [(section15WordAppendGraphIso word pair).componentEquiv_componentOf] at compared
  exact compared.symm

/-- The actual appended pair, not some arbitrary bad vertex, carries the
first violated cap and both proved doubled bounds. -/
theorem section15WordAppend_bad_component {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ) (gammaPositive : 1 ≤ Gamma)
    (prior : (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma)
    (bad : ¬ (orderedPhysicalCollisionWordGraph (word ++ [pair])).Section15ComponentCaps Lambda Gamma) :
    let graph := orderedPhysicalCollisionWordGraph (word ++ [pair])
    Fintype.card (graph.ComponentVertex (graph.componentOf pair.1.1)) ≤ 2 * Lambda ∧
      (graph.componentSubgraph (graph.componentOf pair.1.1)).circuitRank ≤ 2 * (Gamma : ℤ) ∧
      (Lambda < Fintype.card (graph.ComponentVertex (graph.componentOf pair.1.1)) ∨
        (Gamma : ℤ) < (graph.componentSubgraph (graph.componentOf pair.1.1)).circuitRank) := by
  have insertedBad : ¬ ((orderedPhysicalCollisionWordGraph word).insertEdge
      pair.1.1 pair.1.2).Section15ComponentCaps Lambda Gamma := by
    intro bounded
    apply bad
    intro vertex
    rw [section15WordAppendGraph_size, section15WordAppendGraph_rank]
    exact bounded vertex
  dsimp only
  rw [section15WordAppendGraph_size, section15WordAppendGraph_rank]
  exact (orderedPhysicalCollisionWordGraph word).section15_insertEdge_bad_component
    Lambda Gamma gammaPositive prior pair.1.1 pair.1.2 insertedBad

end
end Boltzmann.Molecule
