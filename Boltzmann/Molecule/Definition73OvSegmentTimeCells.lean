module

public import Boltzmann.Molecule.Definition73EdgeTimeCells
public import Boltzmann.Molecule.ODeletionCSkeleton

/-!
# The original maximal-ov-segment temporal partition

Locked source: arXiv:2408.07818v3, Definition 3.1(2),(4),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 26--28 and 64--65.
The temporal cell of an ORIGINAL maximal ov-segment is the union of the
literal edge-time cells for the edge identities in that represented
segment. Original O-serial equivalence, not phase equality or an arbitrary
quotient, determines which edges are grouped.

The exact original edge partition and original segment membership prove
that every nonnegative query belongs to exactly one segment on its line.
Ownership quantifies over every member of the original represented edge
class; no independently chosen particle representative is assumed. Empty
lines and reflexive singleton segments are retained.

Only original line well-formedness and strict parent-time ordering are
needed. Atom times may be arbitrary real numbers. This is a temporal
partition and does not yet claim that each segment cell is nonempty,
order-connected, horizon-meeting, free flight or genuinely maximal.
No C-only law, regularity, phase agreement, time injectivity, supplied
piece equivalence, associated reduction or Proposition 7.5 is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence}

/-- The literal union of original edge-time cells in this original
represented maximal ov-segment, retaining each actual edge identity. -/
def definition73OvSegmentTimeCell (times : Definition73RealAtomTimes M)
    (segment : M.MaximalOvSegment) : Set ℝ≥0 :=
  {query | ∃ edge ∈ segment.1, query ∈ definition73EdgeTimeCell times edge}

namespace RawIncidence.LinePathWellFormed

/-- Every physical query belongs to exactly one original maximal
ov-segment of its line, with ownership verified on the entire edge class. -/
theorem existsUnique_segment_mem_definition73OvSegmentTimeCell
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (line : M.Line) (query : ℝ≥0) :
    ∃! segment : M.MaximalOvSegment,
      (∀ edge ∈ segment.1, M.lineOfEdge edge = line) ∧
        query ∈ definition73OvSegmentTimeCell times segment := by
  obtain ⟨edge, properties, unique⟩ :=
    hpath.existsUnique_edge_mem_definition73EdgeTimeCell times horder line query
  refine ⟨M.maximalOvSegmentOf edge, ⟨?_, edge, M.mem_maximalOvSegmentOf edge,
    properties.2⟩, ?_⟩
  · intro other member
    exact (M.lineOfEdge_eq_of_sameMaximalOvSegment
      (M.sameMaximalOvSegment_of_mem_maximalOvSegment (M.maximalOvSegmentOf edge)
        member (M.mem_maximalOvSegmentOf edge))).trans properties.1
  · intro segment segmentProperties
    obtain ⟨other, member, cell⟩ := segmentProperties.2
    have equal : other = edge := unique other ⟨segmentProperties.1 other member, cell⟩
    subst other
    exact M.eq_maximalOvSegmentOf_of_mem segment member

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
