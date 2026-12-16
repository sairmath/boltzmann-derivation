module

public import Boltzmann.Estimates.Prop129ActualSingleRootBudget
public import Boltzmann.Estimates.Prop129ClosedPrefixCycles
public import Boltzmann.Estimates.Prop1213OriginalBoundaryPrefix
public import Boltzmann.Molecule.Section10.ExactConnectionAlternative

/-!
# Original exact F membership eliminates the original single-root term

Use Proposition 10.4(9) on the literal original physical closed prefix.
Its three original alternatives contradict the corresponding graph single
conditions via the proved connection and component-cycle readers. Then
the SAME actual O-prefix has at most two graph single roots per actual
deleted atom. No original vanishing or exception count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- The original exact F clauses, via Proposition 10.4(9), leave no graph
single roots on ANY original physical closed prefix, including the top. -/
theorem q129_original_closed_prefix_no_single_roots (M : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters M)
    (upper : AtomLayer M.data.layers.bounds) :
    q129GraphSingleRoots
      ((M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (M.data.layers.regularClosedPrefixAtoms upper))
      (M.data.layers.linesCrossingAt upper) (linesWithInitialLink M) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro line single
  simp only [q129GraphSingleRoots, Finset.mem_filter] at single
  obtain ⟨crossing, noOther, noInitial, noCycle⟩ := single
  rcases M.exactF_closedPrefix_connection_alternative exactF upper line crossing with
    ⟨other, otherCrossing, different, connected⟩ | cycle | linked
  · exact different (noOther other otherCrossing
      (q129_line_graph_same_of_lines_connected M.data M.wellFormed _ connected))
  · exact noCycle ((q129_closed_prefix_line_cycle_iff M.data M.wellFormed upper line).mp cycle)
  · obtain ⟨support, relation, initial⟩ := linked
    apply noInitial support ((mem_linesWithInitialLink M support).mpr initial)
    rcases relation with same | connected
    · subst support
      exact Relation.EqvGen.refl line
    · exact q129_line_graph_same_of_lines_connected M.data M.wellFormed _ connected

/-- The genuine O-prefix has at most twice its actual deletion count in
single roots on the exact pullback of an original physical closed prefix.
Both root and initial markings use that SAME trace's actual line map. -/
theorem q129_actual_closed_prefix_graph_single_roots_bound (M N : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (upper : AtomLayer M.data.layers.bounds) :
    (q129GraphSingleRoots
      ((N.data.incidence.lineCollisionGraph N.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (Finset.univ.filter fun atom =>
          trace.retainedAtomEmbedding atom ∈ M.data.layers.regularClosedPrefixAtoms upper))
      ((M.data.layers.linesCrossingAt upper).map trace.lineEquiv.toEmbedding)
      ((linesWithInitialLink M).map trace.lineEquiv.toEmbedding)).card ≤ 2 * trace.stepCount := by
  have bound := q129_actual_prefix_single_roots_bound trace
    (M.data.layers.regularClosedPrefixAtoms upper) (M.data.layers.linesCrossingAt upper)
    (linesWithInitialLink M)
  rw [q129_original_closed_prefix_no_single_roots M exactF upper, Finset.card_empty, Nat.zero_add] at bound
  exact bound

end Boltzmann.HardSphere
