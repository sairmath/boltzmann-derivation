module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Boltzmann.Molecule.Layering

/-!
# Aggregating per-layer line counts

Definition 3.20's clause (1a) bounds the lines of a molecule one layer at a
time.  Any route from those bounds to a bound on the raw `lineCount` has to
aggregate over layers, and this module supplies the aggregation.

The aggregation is not exact.  Ordered lifespans are asserted only for a line
that carries an atom, so an atom-free line may finish below where it starts
and then occur in no layer at all.  The bound below therefore carries an
explicit atom-free term.  That term is not controlled by clause (1a), and
nothing here controls it.
-/

@[expose] public section

namespace Boltzmann.Molecule

open scoped BigOperators

variable {M : RawIncidence}

namespace RawIncidence

/-- The particle lines carrying no atom at all.  Ordered lifespans say
nothing about these. -/
noncomputable def atomFreeLines (M : RawIncidence) : Finset M.Line := by
  classical
  exact M.lineFinset.filter fun line => ¬ ∃ atom : M.Atom, M.AtomOnLine atom line

theorem mem_atomFreeLines (M : RawIncidence) (line : M.Line) :
    line ∈ M.atomFreeLines ↔ ¬ ∃ atom : M.Atom, M.AtomOnLine atom line := by
  classical
  simp [atomFreeLines, M.mem_lineFinset]

end RawIncidence

namespace LayerData

/-- **A line carrying an atom occurs in its own start layer.** -/
theorem lineOccursAt_startLayer (data : LayerData M) (h : data.WellFormed)
    (line : M.Line) (hatom : ∃ atom : M.Atom, M.AtomOnLine atom line) :
    data.LineOccursAt line (data.startLayer line) :=
  ⟨le_refl _, h.hasOrderedLifespans line hatom⟩

/-- **Every line either occurs in some layer or carries no atom.**

The per-layer line sets therefore cover the whole line carrier apart from the
atom-free lines. -/
theorem lineFinset_subset_biUnion_linesOccurringAt_union_atomFreeLines
    (data : LayerData M) (h : data.WellFormed) :
    M.lineFinset ⊆
      (Finset.univ.biUnion data.linesOccurringAt) ∪ M.atomFreeLines := by
  classical
  intro line _
  by_cases hatom : ∃ atom : M.Atom, M.AtomOnLine atom line
  · refine Finset.mem_union_left _ ?_
    refine Finset.mem_biUnion.mpr ⟨data.startLayer line, Finset.mem_univ _, ?_⟩
    simp only [linesOccurringAt, Finset.mem_filter]
    exact ⟨M.mem_lineFinset line, data.lineOccursAt_startLayer h line hatom⟩
  · exact Finset.mem_union_right _
      ((M.mem_atomFreeLines line).mpr hatom)

/-- **The raw line count is bounded by the per-layer line counts, plus the
atom-free lines.**

The atom-free term is genuine: an atom-free line need not occur in any layer,
so no per-layer bound sees it. -/
theorem lineCount_le_sum_card_linesOccurringAt_add_card_atomFreeLines
    (data : LayerData M) (h : data.WellFormed) :
    M.lineCount ≤
      (∑ layer : AtomLayer data.bounds, (data.linesOccurringAt layer).card) +
        M.atomFreeLines.card := by
  classical
  calc M.lineCount = M.lineFinset.card := (M.card_lineFinset).symm
    _ ≤ ((Finset.univ.biUnion data.linesOccurringAt) ∪
          M.atomFreeLines).card :=
        Finset.card_le_card
          (data.lineFinset_subset_biUnion_linesOccurringAt_union_atomFreeLines h)
    _ ≤ (Finset.univ.biUnion data.linesOccurringAt).card +
          M.atomFreeLines.card := Finset.card_union_le _ _
    _ ≤ (∑ layer : AtomLayer data.bounds,
          (data.linesOccurringAt layer).card) +
        M.atomFreeLines.card := by
        exact Nat.add_le_add_right (Finset.card_biUnion_le) _

/-- **What clause (1a) does not see.**

Clause (1a) of Definition 3.20 bounds the lines *crossing* a layer, while the
aggregation above is over the lines *occurring* in it.  The difference is
exactly the lines whose lifespan finishes at that layer. -/
theorem linesOccurringAt_subset_linesCrossingAt_union_finishingAt
    (data : LayerData M) (layer : AtomLayer data.bounds) :
    data.linesOccurringAt layer ⊆
      data.linesCrossingAt layer ∪
        (by classical
          exact M.lineFinset.filter fun line =>
            (data.finishLayer line).endpointIndex = layer.1) := by
  classical
  intro line hline
  simp only [linesOccurringAt, Finset.mem_filter] at hline
  obtain ⟨hmem, hoccurs⟩ := hline
  rw [data.lineOccursAt_iff_endpointIndex] at hoccurs
  by_cases hcross : data.LineCrossesAt line layer
  · exact Finset.mem_union_left _
      (by simp only [linesCrossingAt, Finset.mem_filter]; exact ⟨hmem, hcross⟩)
  · refine Finset.mem_union_right _ ?_
    have hnot := hcross
    rw [data.lineCrossesAt_iff_endpointIndex] at hnot
    show line ∈ M.lineFinset.filter fun line =>
      (data.finishLayer line).endpointIndex = layer.1
    simp only [Finset.mem_filter]
    refine ⟨hmem, ?_⟩
    omega

end LayerData

end Boltzmann.Molecule
