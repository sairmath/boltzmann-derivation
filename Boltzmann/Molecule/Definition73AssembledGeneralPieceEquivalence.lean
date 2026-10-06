module

public import Boltzmann.Molecule.Definition73AssembledOvSegmentMaximality
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Original maximal ov-segments and all actual global maximal pieces

Locked source: arXiv:2408.07818v3, Definitions 3.1(4), 3.7--3.8,
equations (7.3)--(7.4) and Remark 7.4(1), printed pages 26--28 and
64--65. Each original represented maximal ov-segment supplies an actual
globally maximal piece on its literal union time cell. An actual member
edge is chosen only to supply the constructor's particle label and phase;
the exact readers are proved for every original member edge.

Injectivity follows from the original segment temporal partition and an
actual point of the constructed piece. Surjectivity begins with ANY global
maximal piece and ANY point of its full carrier, including points beyond
the observation horizon. The original normalized labeling determines its
line, the segment partition supplies a segment, and genuine shared-point
maximal-piece uniqueness identifies the constructed and given pieces.

No C-only restriction or singleton-segment/edge shortcut is used. Complete
regular C/O data, positive diameter, strict parent order, explicit time
injectivity and closed atom-time horizon bounds remain. Empty lines,
zero-time incoming pieces and horizon-terminal outgoing pieces are retained.
No phase alignment, assumed maximality or arbitrary piece bijection is
supplied. Side incidences, the remaining associated-reduction fields and
the prescribed physical-indicator identity remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hregular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ))

/-- The actual globally maximal piece of this original segment, constructed
using a genuine member edge rather than an assumed representative alignment. -/
def definition73AssembledGeneralSegmentPiece (segment : M.MaximalOvSegment) :
    MaximalTrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon := by
  let edge : M.Edge := segment.nonempty.choose
  have member : edge ∈ segment.1 := segment.nonempty.choose_spec
  exact ⟨hpath.definition73AssembledOvSegmentLinearPiece labels presentations epsilon
      state hregular horder horizon htimes segment edge member,
    hpath.isMaximal_definition73AssembledOvSegmentLinearPiece labels presentations
      hepsilon state hregular horder hinjective horizon htimes segment edge member⟩

/-- Particle and virtual-phase readers hold for every actual member edge;
the complete original union-cell carrier is unchanged. -/
theorem definition73AssembledGeneralSegmentPiece_spec
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
    let piece := hpath.definition73AssembledGeneralSegmentPiece labels presentations
      hepsilon state hregular horder hinjective horizon htimes segment
    piece.1.particle = labels (M.lineOfEdge edge) ∧
      piece.1.times = definition73OvSegmentTimeCell state.2 segment ∧
        piece.1.virtualPhase = state.1 edge := by
  let chosen : M.Edge := segment.nonempty.choose
  have chosenMember : chosen ∈ segment.1 := segment.nonempty.choose_spec
  have actual := hpath.definition73AssembledOvSegmentLinearPiece_spec labels presentations
    epsilon state hregular horder horizon htimes segment chosen chosenMember
  have same := M.sameMaximalOvSegment_of_mem_maximalOvSegment segment chosenMember member
  have owner := M.lineOfEdge_eq_of_sameMaximalOvSegment same
  have phase := hpath.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state hregular same
  change
    (hpath.definition73AssembledOvSegmentLinearPiece labels presentations epsilon
      state hregular horder horizon htimes segment chosen chosenMember).particle =
        labels (M.lineOfEdge edge) ∧
    (hpath.definition73AssembledOvSegmentLinearPiece labels presentations epsilon
      state hregular horder horizon htimes segment chosen chosenMember).times =
        definition73OvSegmentTimeCell state.2 segment ∧
    (hpath.definition73AssembledOvSegmentLinearPiece labels presentations epsilon
      state hregular horder horizon htimes segment chosen chosenMember).virtualPhase = state.1 edge
  exact ⟨actual.1.trans (congrArg labels owner), actual.2.1, actual.2.2.trans phase⟩

/-- The original segment-cell partition and actual shared-point maximality
prove bijectivity onto all global maximal pieces, without horizon truncation. -/
theorem definition73AssembledGeneralSegmentPiece_bijective :
    Function.Bijective (hpath.definition73AssembledGeneralSegmentPiece labels presentations
      hepsilon state hregular horder hinjective horizon htimes) := by
  let pieces := hpath.definition73AssembledGeneralSegmentPiece labels presentations
    hepsilon state hregular horder hinjective horizon htimes
  have spec (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
      (pieces segment).1.particle = labels (M.lineOfEdge edge) ∧
        (pieces segment).1.times = definition73OvSegmentTimeCell state.2 segment ∧
          (pieces segment).1.virtualPhase = state.1 edge :=
    hpath.definition73AssembledGeneralSegmentPiece_spec labels presentations hepsilon
      state hregular horder hinjective horizon htimes segment edge member
  constructor
  · intro first second equal
    change pieces first = pieces second at equal
    obtain ⟨firstEdge, firstMember⟩ := first.nonempty
    obtain ⟨secondEdge, secondMember⟩ := second.nonempty
    have firstSpec := spec first firstEdge firstMember
    have secondSpec := spec second secondEdge secondMember
    have sameLine : M.lineOfEdge firstEdge = M.lineOfEdge secondEdge := by
      apply labels.injective
      exact firstSpec.1.symm.trans
        ((congrArg (fun piece ↦ piece.1.particle) equal).trans secondSpec.1)
    obtain ⟨query, member⟩ := (pieces first).1.nonempty
    have firstCell : query ∈ definition73OvSegmentTimeCell state.2 first := by
      rw [← firstSpec.2.1]
      exact member
    have secondCell : query ∈ definition73OvSegmentTimeCell state.2 second := by
      rw [← secondSpec.2.1, ← equal]
      exact member
    obtain ⟨segment, _, unique⟩ := hpath.existsUnique_segment_mem_definition73OvSegmentTimeCell
      state.2 horder (M.lineOfEdge firstEdge) query
    have firstOwners : ∀ edge ∈ first.1, M.lineOfEdge edge = M.lineOfEdge firstEdge := by
      intro edge edgeMember
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment
        (M.sameMaximalOvSegment_of_mem_maximalOvSegment first edgeMember firstMember)
    have secondOwners : ∀ edge ∈ second.1, M.lineOfEdge edge = M.lineOfEdge firstEdge := by
      intro edge edgeMember
      exact (M.lineOfEdge_eq_of_sameMaximalOvSegment
        (M.sameMaximalOvSegment_of_mem_maximalOvSegment second edgeMember secondMember)).trans
          sameLine.symm
    exact (unique first ⟨firstOwners, firstCell⟩).trans
      (unique second ⟨secondOwners, secondCell⟩).symm
  · intro piece
    obtain ⟨query, member⟩ := piece.1.nonempty
    obtain ⟨segment, properties, _⟩ := hpath.existsUnique_segment_mem_definition73OvSegmentTimeCell
      state.2 horder (labels.symm piece.1.particle) query
    obtain ⟨edge, edgeMember⟩ := segment.nonempty
    have actual := spec segment edge edgeMember
    refine ⟨segment, ?_⟩
    apply maximalTrajectoryLinearPiece_eq_of_mem (pieces segment) piece
    · exact actual.1.trans ((congrArg labels (properties.1 edge edgeMember)).trans
        (labels.apply_symm_apply piece.1.particle))
    · rw [actual.2.1]
      exact properties.2
    · exact member

/-- The genuine original-segment to all-global-maximal-piece equivalence
for complete regular C/O data. -/
def definition73AssembledGeneralSegmentPieceEquiv :
    M.MaximalOvSegment ≃ MaximalTrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon :=
  Equiv.ofBijective _ (hpath.definition73AssembledGeneralSegmentPiece_bijective labels
    presentations hepsilon state hregular horder hinjective horizon htimes)

/-- The actual equivalence preserves the original particle and phase of
every member edge and the entire original segment's time cell. -/
theorem definition73AssembledGeneralSegmentPieceEquiv_spec
    (segment : M.MaximalOvSegment) (edge : M.Edge) (member : edge ∈ segment.1) :
    let piece := hpath.definition73AssembledGeneralSegmentPieceEquiv labels presentations
      hepsilon state hregular horder hinjective horizon htimes segment
    piece.1.particle = labels (M.lineOfEdge edge) ∧
      piece.1.times = definition73OvSegmentTimeCell state.2 segment ∧
        piece.1.virtualPhase = state.1 edge :=
  hpath.definition73AssembledGeneralSegmentPiece_spec labels presentations hepsilon
    state hregular horder hinjective horizon htimes segment edge member

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
