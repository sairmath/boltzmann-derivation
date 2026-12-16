module

public import Boltzmann.HardSphere.Section15CausalCanonicalWordPrefix
public import Boltzmann.Molecule.Section15CausalWordHistoryCongruence

/-!
# Original component caps under exact word and particle-label transport

Source: arXiv:2408.07818v3, Definitions 3.7, 3.13 and 4.3,
printed pages 27, 29 and 35. The particle-line cap and integer circuit-rank
cap belong to each actual connected component. A carrier-exact multigraph
isomorphism transports both bounds, including isolated particle vertices.

The two word clients use the existing isomorphisms that preserve EVERY
original event position. One changes only each pair's orientation; the
other applies the actual normalized particle-line labeling. Parallel
collisions remain distinct edges. The actual-history client ends at the
same regular trajectory's original strict-past physical word, excluding
any collision at the query itself.

These are representation equivalences, not word rigidity, trajectory
realization, an AE specialization, or a physical error estimate. No cap
positivity, supplied component-count equality, or final invariant is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso

/-- Both original component bounds are invariant under a genuine
multigraph isomorphism, not merely an aggregate cardinality equality. -/
theorem section15ComponentCaps_iff
    {Vertex Edge Vertex' Edge' : Type*}
    [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
    {source : FiniteUndirectedMultigraph Vertex Edge}
    {target : FiniteUndirectedMultigraph Vertex' Edge'}
    (iso : FiniteUndirectedMultigraphIso source target) (Lambda Gamma : ℕ) :
    source.Section15ComponentCaps Lambda Gamma ↔
      target.Section15ComponentCaps Lambda Gamma := by
  have bounds (vertex : Vertex) :
      (Fintype.card (source.ComponentVertex (source.componentOf vertex)) ≤ Lambda ∧
        (source.componentSubgraph (source.componentOf vertex)).circuitRank ≤ (Gamma : ℤ)) ↔
      (Fintype.card (target.ComponentVertex (target.componentOf (iso.vertexEquiv vertex))) ≤ Lambda ∧
        (target.componentSubgraph (target.componentOf (iso.vertexEquiv vertex))).circuitRank ≤
          (Gamma : ℤ)) := by
    have vertices := Fintype.card_congr
      (iso.componentSubgraphVertexEquiv (source.componentOf vertex))
    have ranks := iso.componentSubgraph_circuitRank_eq (source.componentOf vertex)
    rw [iso.componentEquiv_componentOf] at vertices ranks
    rw [vertices, ranks]
  constructor
  · intro bounded vertex
    obtain ⟨original, rfl⟩ := iso.vertexEquiv.surjective vertex
    exact (bounds original).mp (bounded original)
  · intro bounded vertex
    exact (bounds vertex).mpr (bounded (iso.vertexEquiv vertex))

end Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

/-- Changing the orientation of each original collision does not change
the component caps; every event position is retained. -/
theorem section15LineWord_caps_iff_of_sameUnordered {M : RawIncidence}
    {first second : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}}
    (same : Section15SameUnorderedLineWord first second) (Lambda Gamma : ℕ) :
    (section15LineWordGraph first).Section15ComponentCaps Lambda Gamma ↔
      (section15LineWordGraph second).Section15ComponentCaps Lambda Gamma :=
  (section15UnorderedLineWordGraphIso same).section15ComponentCaps_iff Lambda Gamma

/-- The actual normalized labels transport the SAME word's bounds to its
literal physical particle graph, including all repeated pairs. -/
theorem section15LineWord_caps_labels_iff {M : RawIncidence}
    (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (Lambda Gamma : ℕ) :
    (section15LineWordGraph word).Section15ComponentCaps Lambda Gamma ↔
      (orderedPhysicalCollisionWordGraph (section15LineWordLabels labels word)).Section15ComponentCaps
        Lambda Gamma :=
  (section15LineWordLabelGraphIso labels word).section15ComponentCaps_iff Lambda Gamma

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule
open scoped NNReal

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query) (labels : NormalizedLineLabeling M)

/-- The existing canonical line word has precisely the caps of the same
actual trajectory's strict-past physical collision graph. -/
theorem section15_canonicalWord_caps_iff (Lambda Gamma : ℕ) :
    (section15LineWordGraph (regular.strictPastCanonicalCollisionLineWord labels)).Section15ComponentCaps
        Lambda Gamma ↔
      (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
        Lambda Gamma := by
  rw [section15LineWord_caps_labels_iff labels,
    regular.section15_canonicalWord_labels_eq labels]

/-- An unordered positionwise identification with the actual canonical
word suffices; equality of ordered witnesses is not required. -/
theorem section15_actualWord_caps_iff_of_sameUnordered
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (same : Section15SameUnorderedLineWord word
      (regular.strictPastCanonicalCollisionLineWord labels)) (Lambda Gamma : ℕ) :
    (section15LineWordGraph word).Section15ComponentCaps Lambda Gamma ↔
      (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
        Lambda Gamma :=
  (section15LineWord_caps_iff_of_sameUnordered same Lambda Gamma).trans
    (regular.section15_canonicalWord_caps_iff labels Lambda Gamma)

end Boltzmann.HardSphere.RegularTrajectoryOn

end
