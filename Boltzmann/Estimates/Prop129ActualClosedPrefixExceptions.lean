module

public import Boltzmann.Estimates.Prop129OriginalSingleRoots
public import Boltzmann.Molecule.ActualODeletionPrefixReaders

/-!
# Actual molecular Clause 8 exceptions on the physical closed prefix

The SAME retained-atom embedding reads the exact current physical prefix.
The actual line map reads both its crossings and its original initial-link
support. Original Definition 3.19 exceptions embed into the proved graph
single-root set using actual line convexity and the exact cycle reader.
Hence at most twice the actual O-prefix step count are exceptions. The
source R budget and the thin-successor presentation are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

/-- Exact physical closed-prefix transport through the actual composite
retained-atom embedding; no region alignment is supplied as a premise. -/
theorem q129_actual_prefix_closed_atoms {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (upper : AtomLayer source.layers.bounds) :
    (Finset.univ.filter fun atom =>
      trace.retainedAtomEmbedding atom ∈ source.layers.regularClosedPrefixAtoms upper) =
      target.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper) := by
  obtain ⟨bounds, read⟩ := trace.atomLayer_retainedAtomEmbedding
  ext atom
  have physical := congrArg Subtype.val (read atom)
  simp only [AtomLayer.val_cast] at physical
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    LayerData.mem_regularClosedPrefixAtoms, AtomLayer.val_cast]
  omega

/-- Physical closed prefixes are line convex by the actual non-strict
parent layer order, even when several atoms occupy the same layer. -/
theorem q129_closed_prefix_line_convex (data : MoleculeData) (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds) :
    data.incidence.r105LineConvex (data.layers.regularClosedPrefixAtoms upper) := by
  intro line first middle last _ lastInside between
  have ordered := RawIncidence.r105_atomLayer_le_of_between wf.linePathWellFormed
    wf.layerWellFormed.parentLayersMonotone between
  exact (data.layers.mem_regularClosedPrefixAtoms upper middle).mpr
    (ordered.2.trans ((data.layers.mem_regularClosedPrefixAtoms upper last).mp lastInside))

/-- Every original molecular exception on this actual physical prefix is
one of the graph single roots, with the original initial support marking. -/
theorem q129_closed_prefix_single_lines_subset_graph (M : LabeledMolecule)
    (upper : AtomLayer M.data.layers.bounds) :
    M.data.tr129SingleLines M.wellFormed upper (M.data.layers.regularClosedPrefixAtoms upper) ⊆
      q129GraphSingleRoots
        ((M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
          (M.data.layers.regularClosedPrefixAtoms upper))
        (M.data.layers.linesCrossingAt upper) (linesWithInitialLink M) := by
  intro line member
  obtain ⟨crossing, missing⟩ := Finset.mem_filter.mp member
  have connected := q129_line_graph_connected_iff M.data M.wellFormed
    (M.data.layers.regularClosedPrefixAtoms upper) (q129_closed_prefix_line_convex M.data M.wellFormed upper)
  simp only [q129GraphSingleRoots, Finset.mem_filter]
  refine ⟨crossing, ?_, ?_, ?_⟩
  · intro other otherCrossing joined
    by_contra different
    rcases (connected line other).mp joined with same | via
    · exact different same.symm
    · exact missing (Or.inr (Or.inr ⟨other, different,
        (M.data.layers.mem_linesCrossingAt upper other).mp otherCrossing, via⟩))
  · intro support initial joined
    apply missing
    apply Or.inl
    refine ⟨support, ?_, (mem_linesWithInitialLink M support).mp initial⟩
    rcases (connected line support).mp joined with same | via
    · exact Or.inl same.symm
    · exact Or.inr via
  · intro positive
    exact missing (Or.inr (Or.inl
      ((q129_closed_prefix_line_cycle_iff M.data M.wellFormed upper line).mpr positive)))

/-- Actual molecular exceptions obey the printed two-per-deletion
constant, derived from original ExactIsF and the SAME actual O-prefix.
Neither an add-back bound nor original single-set vanishing is assumed. -/
theorem q129_actual_closed_prefix_exceptions_le_steps (M N : LabeledMolecule)
    {parameters : MoleculeData.Definition320Parameters}
    (exactF : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (upper : AtomLayer M.data.layers.bounds) :
    (N.data.tr129SingleLines N.wellFormed (AtomLayer.cast trace.bounds_eq upper)
      (N.data.layers.regularClosedPrefixAtoms (AtomLayer.cast trace.bounds_eq upper))).card ≤
        2 * trace.stepCount := by
  have graphBound := q129_actual_closed_prefix_graph_single_roots_bound M N exactF trace upper
  rw [q129_actual_prefix_closed_atoms, q1213_actual_prefix_crossing_lines,
    q1213_actual_prefix_initial_support] at graphBound
  exact (Finset.card_le_card
    (q129_closed_prefix_single_lines_subset_graph N (AtomLayer.cast trace.bounds_eq upper))).trans graphBound

end Boltzmann.HardSphere
