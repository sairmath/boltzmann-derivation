module

public import Boltzmann.Molecule.Section10.InitialGainConnectionAlternative
public import Boltzmann.Estimates.Prop129ActualClauseEight

/-!
# Actual Proposition 12.9(8) exceptions with original link-or-gain support

This is the support producer used by the absent-lower branch of
Propositions 12.15/12.17. The original shared corrected Exact F source
eliminates original single roots. The existing actual O-deletion theorem
then gives the unchanged two-per-step budget. Every marking is transported
by the SAME actual line equivalence; no fake link or final bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Original support is the selected link-or-gain support of the actual
corrected source; it is not recomputed after a deletion. -/
def q129InitialGainSupport (source : InitialGainMolecule) :
    Finset source.molecule.data.incidence.Line :=
  Finset.univ.filter (source.gain.LineHasInitialSupport source.molecule.wellFormed)

@[simp] theorem q129_mem_initialGainSupport (source : InitialGainMolecule)
    (line : source.molecule.data.incidence.Line) :
    line ∈ q129InitialGainSupport source ↔
      source.gain.LineHasInitialSupport source.molecule.wellFormed line := by
  simp [q129InitialGainSupport]

/-- The corrected original clauses themselves leave no graph single
roots, on every literal physical closed prefix, including the top. -/
theorem q129_initialGain_original_no_single_roots (source : InitialGainMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (upper : AtomLayer source.molecule.data.layers.bounds) :
    q129GraphSingleRoots
      ((source.molecule.data.incidence.lineCollisionGraph
        source.molecule.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (source.molecule.data.layers.regularClosedPrefixAtoms upper))
      (source.molecule.data.layers.linesCrossingAt upper) (q129InitialGainSupport source) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro line single
  simp only [q129GraphSingleRoots, Finset.mem_filter] at single
  obtain ⟨crossing, noOther, noInitial, noCycle⟩ := single
  rcases source.exactF_closedPrefix_initialSupport_alternative member upper line crossing with
    ⟨other, otherCrossing, different, connected⟩ | cycle | supported
  · exact different (noOther other otherCrossing
      (q129_line_graph_same_of_lines_connected source.molecule.data source.molecule.wellFormed _ connected))
  · exact noCycle ((q129_closed_prefix_line_cycle_iff source.molecule.data source.molecule.wellFormed
      upper line).mp cycle)
  · obtain ⟨support, relation, initial⟩ := supported
    apply noInitial support ((q129_mem_initialGainSupport source support).mpr initial)
    rcases relation with same | connected
    · subst support
      exact Relation.EqvGen.refl line
    · exact q129_line_graph_same_of_lines_connected source.molecule.data source.molecule.wellFormed _ connected

/-- Actual O-prefix graph exceptions have the original constant two;
both root sets are transported by that prefix's real line equivalence. -/
theorem q129_initialGain_actual_graph_bound (source : InitialGainMolecule) (target : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (upper : AtomLayer source.molecule.data.layers.bounds) :
    (q129GraphSingleRoots
      ((target.data.incidence.lineCollisionGraph target.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (Finset.univ.filter fun atom =>
          trace.retainedAtomEmbedding atom ∈ source.molecule.data.layers.regularClosedPrefixAtoms upper))
      ((source.molecule.data.layers.linesCrossingAt upper).map trace.lineEquiv.toEmbedding)
      ((q129InitialGainSupport source).map trace.lineEquiv.toEmbedding)).card ≤ 2 * trace.stepCount := by
  have bound := q129_actual_prefix_single_roots_bound trace
    (source.molecule.data.layers.regularClosedPrefixAtoms upper)
    (source.molecule.data.layers.linesCrossingAt upper) (q129InitialGainSupport source)
  rw [q129_initialGain_original_no_single_roots source member upper,
    Finset.card_empty, Nat.zero_add] at bound
  exact bound

/-- Original molecular Clause 8 exceptions, changing only the terminal
initial support alternative. The target support is the actual prefix image
of the source's selected identities. -/
def q129InitialGainSingleLines (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (upper : AtomLayer target.data.layers.bounds) (atoms : Finset target.data.incidence.Atom) :
    Finset target.data.incidence.Line :=
  (target.data.layers.linesCrossingAt upper).filter fun line =>
    ¬ ((∃ support ∈ (q129InitialGainSupport source).map trace.lineEquiv.toEmbedding,
        support = line ∨ target.data.incidence.LinesConnectedVia atoms line support) ∨
      target.data.incidence.LineConnectedToCycleWithin target.wellFormed.bondOrientation atoms line ∨
      ∃ other : target.data.incidence.Line, other ≠ line ∧
        other ∈ target.data.layers.linesCrossingAt upper ∧
        target.data.incidence.LinesConnectedVia atoms line other)

/-- Every actual molecular exception is one of the actual graph single
roots, with the same original mixed support marking. -/
theorem q129_initialGain_closed_single_subset_graph (source : InitialGainMolecule)
    (target : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data target.data)
    (upper : AtomLayer target.data.layers.bounds) :
    q129InitialGainSingleLines source target trace upper (target.data.layers.regularClosedPrefixAtoms upper) ⊆
      q129GraphSingleRoots
        ((target.data.incidence.lineCollisionGraph target.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (target.data.layers.regularClosedPrefixAtoms upper))
        (target.data.layers.linesCrossingAt upper)
        ((q129InitialGainSupport source).map trace.lineEquiv.toEmbedding) := by
  intro line belongs
  obtain ⟨crossing, missing⟩ := Finset.mem_filter.mp belongs
  have connected := q129_line_graph_connected_iff target.data target.wellFormed
    (target.data.layers.regularClosedPrefixAtoms upper)
    (q129_closed_prefix_line_convex target.data target.wellFormed upper)
  simp only [q129GraphSingleRoots, Finset.mem_filter]
  refine ⟨crossing, ?_, ?_, ?_⟩
  · intro other otherCrossing joined
    by_contra different
    rcases (connected line other).mp joined with same | via
    · exact different same.symm
    · exact missing (Or.inr (Or.inr ⟨other, different, otherCrossing, via⟩))
  · intro support initial joined
    apply missing
    apply Or.inl
    refine ⟨support, initial, ?_⟩
    rcases (connected line support).mp joined with same | via
    · exact Or.inl same.symm
    · exact Or.inr via
  · intro positive
    exact missing (Or.inr (Or.inl
      ((q129_closed_prefix_line_cycle_iff target.data target.wellFormed upper line).mpr positive)))

/-- The same actual physical closed prefix has at most two mixed-support
exceptions per genuine O-deletion step, derived from corrected Exact F. -/
theorem q129_initialGain_actual_closed_exceptions (source : InitialGainMolecule)
    (target : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (upper : AtomLayer source.molecule.data.layers.bounds) :
    (q129InitialGainSingleLines source target trace (AtomLayer.cast trace.bounds_eq upper)
      (target.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper))).card ≤
      2 * trace.stepCount := by
  have graphBound := q129_initialGain_actual_graph_bound source target member trace upper
  rw [q129_actual_prefix_closed_atoms, q1213_actual_prefix_crossing_lines] at graphBound
  exact (Finset.card_le_card (q129_initialGain_closed_single_subset_graph source target trace _)).trans graphBound

/-- The needed actual thin-prefix Clause 8 producer, now accepting the
shared corrected source and using unchanged physical layers and constants. -/
theorem q129_initialGain_actual_clause_eight_steps (source : InitialGainMolecule)
    (target : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}
    (member : source.ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (view : target.data.layers.Refinement) (empty : view.deleted = ∅)
    (layer : AtomLayer target.data.layers.bounds) (xi : ThinLayer target.data.layers.bounds)
    (zero : xi.index = 0) (successor : xi.layer.val = layer.val + 1) :
    (q129InitialGainSingleLines source target trace layer (view.atomsThinIio xi)).card ≤
      2 * trace.stepCount := by
  rw [q129_actual_thin_successor_prefix target.data view empty layer xi zero successor]
  let original := AtomLayer.cast trace.bounds_eq.symm layer
  have same : AtomLayer.cast trace.bounds_eq original = layer := by
    apply Subtype.ext
    simp only [original, AtomLayer.val_cast]
  have count := q129_initialGain_actual_closed_exceptions source target member trace original
  rw [same] at count
  exact count

end
end Boltzmann.HardSphere
