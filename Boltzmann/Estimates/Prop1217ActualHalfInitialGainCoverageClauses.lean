module

public import Boltzmann.Estimates.Prop1217InitialGainEndpointCharges

/-!
# Actual half source coverage from the original clauses below the top

Keep the genuine selected boundary and the same actual O-prefix. Original
Clause B and gain-aware Clause D strictly below the top eliminate graph
single roots on that boundary's physical closed prefix. The actual prefix
creates at most two exceptions per deletion. A retained line missing its
original support is one of those genuine molecular exceptions.

The selected successor layer makes every positive boundary strictly below
the top, even when the successor is the top. The H0 case already has true
original LINK support. No complete family membership, top Clause D,
single-root vanishing, desired count, tally, or error-to-regular cast is an
input. The original linked and disjoint unary carriers are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Combinatorics

private theorem coverageOriginalSingleRoots (source : InitialGainMolecule)
    (upper : AtomLayer source.molecule.data.layers.bounds)
    (clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.val ≤ upper.val →
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (clauseD : ∀ layer : AtomLayer source.molecule.data.layers.bounds, layer.val ≤ upper.val →
      source.gain.Definition320ClauseDAt source.molecule.wellFormed layer) :
    q129GraphSingleRoots
      ((source.molecule.data.incidence.lineCollisionGraph
        source.molecule.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
        (source.molecule.data.layers.regularClosedPrefixAtoms upper))
      (source.molecule.data.layers.linesCrossingAt upper) (q129InitialGainSupport source) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro line single
  simp only [q129GraphSingleRoots, Finset.mem_filter] at single
  obtain ⟨crossing, noOther, noInitial, noCycle⟩ := single
  rcases source.molecule.data.initialGain_regularClosedPrefix_connection_alternative_of_clauses
      source.molecule.wellFormed source.gain upper clauseB clauseD line crossing with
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

private theorem coverageLinkedSupport (source : InitialGainMolecule) (target : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data target.data) (line : target.data.incidence.Line)
    (linked : target.data.LineHasInitialLink target.wellFormed line) :
    line ∈ (q129InitialGainSupport source).map trace.lineEquiv.toEmbedding := by
  classical
  have belongs := (mem_linesWithInitialLink target line).mpr linked
  rw [← q1213_actual_prefix_initial_support source.molecule target trace] at belongs
  obtain ⟨original, oldMember, same⟩ := Finset.mem_map.mp belongs
  exact Finset.mem_map.mpr ⟨original,
    (q129_mem_initialGainSupport source original).mpr
      (Or.inl ((mem_linesWithInitialLink source.molecule original).mp oldMember)), same⟩

private theorem coverageRetainedSelected {target : LabeledMolecule}
    {view : target.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K)
    {line : target.data.incidence.Line} (member : line ∈ q1217HalfNoneRetained sel) :
    line ∈ sel.lineSet := by
  classical
  unfold q1217HalfNoneRetained at member
  split_ifs at member
  · exact member
  · exact (Finset.mem_sdiff.mp member).1

/-- The original natural below-top clauses cover the same half retained
selection by literal LINK support and its disjoint original gain branch,
with at most two missing supports per actual O deletion. -/
theorem q1217_actual_half_initial_gain_charge_coverage_of_clauses
    (source : InitialGainMolecule) (target : LabeledMolecule)
    (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (clauseB : ∀ layer, source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (trace : ODeletionPrefix source.molecule.data target.data)
    (view : target.data.layers.Refinement) (empty : view.deleted = ∅)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper target view gamma K) :
    (q1217HalfNoneRetained sel).card ≤
      (q1217HalfLinkedRetained sel).card + (q1217HalfGainOnlyRetained source target trace sel).card +
        2 * trace.stepCount := by
  classical
  have currentLowest : target.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact lowest
  have coverage : (q1217HalfNoneRetained sel).card ≤
      (q1217HalfInitialGainRetained source target trace sel).card + 2 * trace.stepCount := by
    cases boundary : sel.boundary with
    | none =>
        have supported : q1217HalfNoneRetained sel ⊆ q1217HalfInitialGainRetained source target trace sel := by
          intro line retained
          have initial := (q1213_boundary_lineSet_subset target view sel.boundary sel.layerOne sel.thinIndex).1
            (coverageRetainedSelected sel retained)
          rw [boundary] at initial
          exact Finset.mem_filter.mpr ⟨retained, line,
            coverageLinkedSupport source target trace line ((mem_linesWithInitialLink target line).mp initial),
            Or.inl rfl⟩
        exact (Finset.card_le_card supported).trans (Nat.le_add_right _ _)
    | some layer =>
        have successor := sel.adjacent
        rw [boundary] at successor
        change layer.val + 1 = sel.layerOne.val at successor
        let original := AtomLayer.cast trace.bounds_eq.symm layer
        have below : original.val < source.molecule.data.layers.bounds.ellHi := by
          have upper := AtomLayer.le_upper sel.layerOne
          have highest := congrArg LayerBounds.ellHi trace.bounds_eq
          simp only [original, AtomLayer.val_cast]
          omega
        have originalEmpty := coverageOriginalSingleRoots source original
          (fun ell _ => clauseB ell) (fun ell before => lowerD ell (lt_of_le_of_lt before below))
        have graphBound := q129_actual_prefix_single_roots_bound trace
          (source.molecule.data.layers.regularClosedPrefixAtoms original)
          (source.molecule.data.layers.linesCrossingAt original) (q129InitialGainSupport source)
        rw [originalEmpty, Finset.card_empty, Nat.zero_add,
          q129_actual_prefix_closed_atoms, q1213_actual_prefix_crossing_lines] at graphBound
        have count := (Finset.card_le_card
          (q129_initialGain_closed_single_subset_graph source target trace
            (AtomLayer.cast trace.bounds_eq original))).trans graphBound
        have same : AtomLayer.cast trace.bounds_eq original = layer := by
          apply Subtype.ext
          simp only [original, AtomLayer.val_cast]
        rw [same] at count
        have thinCount : (q129InitialGainSingleLines source target trace layer
            (view.atomsThinIio ⟨sel.layerOne, 0⟩)).card ≤ 2 * trace.stepCount := by
          rw [q129_actual_thin_successor_prefix target.data view empty layer
            ⟨sel.layerOne, 0⟩ rfl successor.symm]
          exact count
        have missing := (Finset.card_le_card
          (q1217_initialGain_missing_subset_single source target trace currentLowest sel layer boundary)).trans thinCount
        have partition := Finset.card_le_card_sdiff_add_card
          (s := q1217HalfNoneRetained sel) (t := q1217HalfInitialGainRetained source target trace sel)
        omega
  rw [q1217_initialGain_retained_partition source target trace sel]
  exact coverage

end Boltzmann.HardSphere
