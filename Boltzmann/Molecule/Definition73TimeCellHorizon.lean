module

public import Boltzmann.Molecule.Definition73OvSegmentTimeCells
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Original edge and maximal-ov-segment cells meet the closed horizon

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c)--(2),(4),
3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
If every original atom time belongs to the closed nonnegative horizon
and parent times are strictly later, each original edge-time cell is
nonempty and its closure meets that horizon. An incoming incidence gives
an actual included endpoint. If there is no incoming incidence, the cell
contains the entire strict future of the horizon, whose closure contains
the horizon itself. In particular the horizon may be zero, and a terminal
event may occur exactly at the horizon without discarding its outgoing cell.

The same properties hold for the literal union of cells of every original
maximal ov-segment, using an actual member of its nonempty edge class.
Empty ends and singleton segments remain present. No C-only, regular-contact,
phase, injectivity, fixed-end exclusion, order-connectedness, free-flight,
maximal-piece, associated-reduction or Proposition 7.5 claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set
open scoped NNReal Topology

noncomputable section

variable {M : RawIncidence}

/-- Every actual edge cell is nonempty and its closure intersects the
closed horizon, including outgoing cells at the terminal event itself. -/
theorem nonempty_and_closureMeetsHorizon_definition73EdgeTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ times atom ∧ times atom ≤ (horizon : ℝ))
    (edge : M.Edge) :
    (definition73EdgeTimeCell times edge).Nonempty ∧
      (closure (definition73EdgeTimeCell times edge) ∩ Icc 0 horizon).Nonempty := by
  by_cases hasBottom : ∃ parent : M.Atom, M.EdgeAtAtomOnSide parent .bottom edge
  · obtain ⟨parent, bottom⟩ := hasBottom
    let query : ℝ≥0 := ⟨times parent, (htimes parent).1⟩
    have member : query ∈ definition73EdgeTimeCell times edge := by
      constructor
      · intro child top
        change times child < times parent
        exact horder parent child ⟨edge,
          hpath.definition73EdgeForm_eq_bond_of_bottom_top bottom top, bottom, top⟩
      · intro other otherBottom
        have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherBottom bottom
        change times parent ≤ times other
        exact le_of_eq (congrArg times equal.symm)
    have within : query ∈ Icc 0 horizon := by
      constructor
      · exact bot_le
      · change times parent ≤ (horizon : ℝ)
        exact (htimes parent).2
    exact ⟨⟨query, member⟩, ⟨query, subset_closure member, within⟩⟩
  · have futureSubset : Ioi horizon ⊆ definition73EdgeTimeCell times edge := by
      intro query after
      have afterReal : (horizon : ℝ) < (query : ℝ) := by
        change horizon < query at after
        exact after
      constructor
      · intro atom _
        exact ((htimes atom).2).trans_lt afterReal
      · intro parent bottom
        exact False.elim (hasBottom ⟨parent, bottom⟩)
    have after : horizon < horizon + 1 := lt_add_of_pos_right horizon zero_lt_one
    have horizonClosure : horizon ∈ closure (definition73EdgeTimeCell times edge) := by
      apply closure_mono futureSubset
      rw [closure_Ioi]
      change horizon ≤ horizon
      exact le_rfl
    exact ⟨⟨horizon + 1, futureSubset after⟩,
      ⟨horizon, horizonClosure, bot_le, le_rfl⟩⟩

/-- The literal original maximal-ov-segment union inherits nonemptiness
and closure-horizon intersection from an actual member edge. -/
theorem nonempty_and_closureMeetsHorizon_definition73OvSegmentTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ times atom ∧ times atom ≤ (horizon : ℝ))
    (segment : M.MaximalOvSegment) :
    (definition73OvSegmentTimeCell times segment).Nonempty ∧
      (closure (definition73OvSegmentTimeCell times segment) ∩ Icc 0 horizon).Nonempty := by
  obtain ⟨edge, member⟩ := segment.nonempty
  have subset : definition73EdgeTimeCell times edge ⊆
      definition73OvSegmentTimeCell times segment := by
    intro query cell
    exact ⟨edge, member, cell⟩
  obtain ⟨⟨query, cell⟩, point, inClosure, inHorizon⟩ :=
    hpath.nonempty_and_closureMeetsHorizon_definition73EdgeTimeCell
      times horder horizon htimes edge
  exact ⟨⟨query, subset cell⟩, ⟨point, closure_mono subset inClosure, inHorizon⟩⟩

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
