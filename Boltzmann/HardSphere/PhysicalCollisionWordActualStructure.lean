module

public import Boltzmann.HardSphere.PhysicalCollisionWordActualEvents
public import Boltzmann.Molecule.PhysicalCollisionWordGraph
public import Boltzmann.Molecule.PhysicalCollisionWordParentOrder

/-!
# Original strict collision graphs and times on the constructed incidence

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.5 and
3.7--3.9, printed pages 25--28. The actual strict collision graph is
identified with the lineCollisionGraph of the explicitly constructed
raw incidence. Both vertex labels and original event clocks are retained,
and every actual parent bond has strictly increasing physical time from
child to parent, derived from the SAME event indices.

The full raw arity conjunction is also discharged by the proved
port-fiber and atom-presentation results. No arity or parent-order
certificate is assumed. This module does not add layer/link data,
a global maximal-piece correspondence, or a closed topological reduction.
The actual query-time collision remains outside this strict event carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- All five original raw arity clauses are derived for the constructed
incidence, including both empty and nonempty ends and both atom sides. -/
theorem physicalCollisionWordRawIncidence_arityWellFormed
    {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    (physicalCollisionWordRawIncidence word).ArityWellFormed :=
  ⟨physicalCollisionWordRawIncidence_bondsHaveTwoPorts word,
    physicalCollisionWordRawIncidence_nonemptyEndsHaveOnePort word,
    physicalCollisionWordRawIncidence_emptyEndsHaveNoPorts word,
    physicalCollisionWordRawIncidence_atomsHaveTwoTopPorts word,
    physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word⟩

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)

/-- An actual parent bond's physical clock is strictly later than its
child's, using the exact chronological index rather than a supplied order. -/
theorem strictPastCollisionWordAtomTime_lt_of_parent
    (parent child :
      (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom)
    (related :
      (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Parent
        parent child) :
    (regular.strictPastCollisionWordAtomTime child : ℝ) <
      (regular.strictPastCollisionWordAtomTime parent : ℝ) := by
  apply (NNReal.coe_lt_coe).2
  apply regular.strictMono_strictPastCollisionTime
  exact physicalCollisionWordRawIncidence_eventIndex_lt_of_parent
    regular.strictPastCollisionOrderedPairs parent child related

/-- The original actual strict event graph maps to the genuinely
constructed incidence graph with explicit unchanged physical identities. -/
def strictPastCollisionWordIncidenceGraphIso :
    letI := regular.strictPastCollisionOccurrenceFintype
    FiniteUndirectedMultigraphIso (@strictCollisionEventGraph d N epsilon gamma query
      regular.strictPastCollisionOccurrenceFintype)
      ((physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).lineCollisionGraph
        (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts
          regular.strictPastCollisionOrderedPairs)) := by
  letI := regular.strictPastCollisionOccurrenceFintype
  exact regular.strictPastCollisionEventGraphIso.trans
    (physicalCollisionWordRawIncidence_graphIso regular.strictPastCollisionOrderedPairs).symm

/-- Original physical particles become their exact constructor line names,
including particles that have no collision. -/
theorem strictPastCollisionWordIncidenceGraphIso_vertex
    (particle : Fin N) :
    letI := regular.strictPastCollisionOccurrenceFintype
    regular.strictPastCollisionWordIncidenceGraphIso.vertexEquiv particle =
      physicalCollisionWordLineEquivIdentity regular.strictPastCollisionOrderedPairs particle := rfl

/-- The graph edge map is the SAME original occurrence-to-C-atom inverse,
after forgetting only the already proved C-kind membership proof. -/
theorem strictPastCollisionWordIncidenceGraphIso_edge
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}) :
    letI := regular.strictPastCollisionOccurrenceFintype
    regular.strictPastCollisionWordIncidenceGraphIso.edgeEquiv event =
      (regular.strictPastCollisionWordAtomOccurrenceEquiv.symm event).1 := rfl

/-- Every original graph event retains its original nonnegative time
on the corresponding constructed atom, not a replacement ordered clock. -/
theorem strictPastCollisionWordIncidenceGraphIso_edge_time
    (event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query}) :
    letI := regular.strictPastCollisionOccurrenceFintype
    regular.strictPastCollisionWordAtomTime
      (regular.strictPastCollisionWordIncidenceGraphIso.edgeEquiv event) = event.1.time :=
  regular.strictPastCollisionWordAtomOccurrenceEquiv_symm_time event

end

end Boltzmann.HardSphere.RegularTrajectoryOn
