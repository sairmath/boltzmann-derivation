module

public import Boltzmann.Molecule.Definition73AssembledEdgePiece
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Actual original-edge and maximal-segment equivalences with assembled pieces

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.8,
Remark 7.4(1), printed pages 25--28 and 64--65. Each original edge's
genuine global maximal piece is constructed by the preceding theorem,
with its exact original particle, incidence time cell and virtual phase.
The resulting choice is proved bijective, not supplied as an alignment.

Injectivity uses the exact temporal partition on each original line and
a genuine point of the piece. Surjectivity starts with any genuine global
maximal piece and ANY of its points, including points beyond the closed
observation horizon. Its normalized particle identifies the original line,
the temporal partition supplies the edge, and shared-point maximal-piece
uniqueness identifies the actual constructed piece. Neither edge counts,
phase injectivity nor an arbitrary enumeration is used.

For the explicit C-only state, the existing original maximal-ov-segment
to original-edge equivalence supplies the segment equivalence. All atom
times remain explicitly in the closed horizon, with strict parent order,
time injectivity, complete regularity and positive diameter. The complete
global carriers retain zero-time incoming and horizon-terminal outgoing
pieces. Side-germ incidences and the remaining topological-reduction
fields are separate obligations; no physical-indicator, prescribed
dynamics or Proposition 7.5 conclusion is asserted here.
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
    (hC : M.IsCMolecule)
    (hregular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ))

/-- The genuine global maximal piece constructed for this original edge. -/
def definition73AssembledEdgePiece (edge : M.Edge) :
    MaximalTrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon :=
  (hpath.existsUnique_definition73AssembledEdgePiece labels presentations hepsilon state
    hC hregular horder hinjective horizon htimes edge).exists.choose

/-- All three original readers of the constructed piece are derived. -/
theorem definition73AssembledEdgePiece_spec (edge : M.Edge) :
    let piece := hpath.definition73AssembledEdgePiece labels presentations hepsilon state
      hC hregular horder hinjective horizon htimes edge
    piece.1.particle = labels (M.lineOfEdge edge) ∧
      piece.1.times = definition73EdgeTimeCell state.2 edge ∧
        piece.1.virtualPhase = state.1 edge :=
  (hpath.existsUnique_definition73AssembledEdgePiece labels presentations hepsilon state
    hC hregular horder hinjective horizon htimes edge).exists.choose_spec

/-- Actual line-cell uniqueness and shared-point maximality prove the
constructed original-edge map bijective over ALL global maximal pieces. -/
theorem definition73AssembledEdgePiece_bijective :
    Function.Bijective (hpath.definition73AssembledEdgePiece labels presentations
      hepsilon state hC hregular horder hinjective horizon htimes) := by
  let pieces := hpath.definition73AssembledEdgePiece labels presentations
    hepsilon state hC hregular horder hinjective horizon htimes
  have spec (edge : M.Edge) :
      (pieces edge).1.particle = labels (M.lineOfEdge edge) ∧
        (pieces edge).1.times = definition73EdgeTimeCell state.2 edge ∧
          (pieces edge).1.virtualPhase = state.1 edge :=
    hpath.definition73AssembledEdgePiece_spec labels presentations hepsilon state
      hC hregular horder hinjective horizon htimes edge
  constructor
  · intro first second equal
    change pieces first = pieces second at equal
    have sameLine : M.lineOfEdge first = M.lineOfEdge second := by
      apply labels.injective
      exact (spec first).1.symm.trans
        ((congrArg (fun piece ↦ piece.1.particle) equal).trans (spec second).1)
    obtain ⟨query, member⟩ := (pieces first).1.nonempty
    have firstCell : query ∈ definition73EdgeTimeCell state.2 first := by
      rw [← (spec first).2.1]
      exact member
    have secondCell : query ∈ definition73EdgeTimeCell state.2 second := by
      rw [← (spec second).2.1, ← equal]
      exact member
    obtain ⟨edge, _, unique⟩ := hpath.existsUnique_edge_mem_definition73EdgeTimeCell
      state.2 horder (M.lineOfEdge first) query
    exact (unique first ⟨rfl, firstCell⟩).trans
      (unique second ⟨sameLine.symm, secondCell⟩).symm
  · intro piece
    obtain ⟨query, member⟩ := piece.1.nonempty
    obtain ⟨edge, properties, _⟩ := hpath.existsUnique_edge_mem_definition73EdgeTimeCell
      state.2 horder (labels.symm piece.1.particle) query
    refine ⟨edge, ?_⟩
    apply maximalTrajectoryLinearPiece_eq_of_mem (pieces edge) piece
    · exact (spec edge).1.trans
        ((congrArg labels properties.1).trans (labels.apply_symm_apply piece.1.particle))
    · rw [(spec edge).2.1]
      exact properties.2
    · exact member

/-- The actual original edge-to-global-maximal-piece equivalence. -/
def definition73AssembledEdgePieceEquiv :
    M.Edge ≃ MaximalTrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon :=
  Equiv.ofBijective _ (hpath.definition73AssembledEdgePiece_bijective labels
    presentations hepsilon state hC hregular horder hinjective horizon htimes)

/-- The equivalence retains the constructed original particle, time cell
and virtual phase; none is replaced by a relabeling convention. -/
theorem definition73AssembledEdgePieceEquiv_spec (edge : M.Edge) :
    let piece := hpath.definition73AssembledEdgePieceEquiv labels presentations hepsilon
      state hC hregular horder hinjective horizon htimes edge
    piece.1.particle = labels (M.lineOfEdge edge) ∧
      piece.1.times = definition73EdgeTimeCell state.2 edge ∧
        piece.1.virtualPhase = state.1 edge :=
  hpath.definition73AssembledEdgePiece_spec labels presentations hepsilon state
    hC hregular horder hinjective horizon htimes edge

/-- Original maximal ov-segments correspond to ALL actual maximal pieces
through the existing exact C-only segment-to-original-edge equivalence. -/
def definition73AssembledSegmentPieceEquiv :
    M.MaximalOvSegment ≃ MaximalTrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon :=
  hC.cSkeletonEdgeEquivEdge.trans
    (hpath.definition73AssembledEdgePieceEquiv labels presentations hepsilon state
      hC hregular horder hinjective horizon htimes)

/-- Exact original readers of the maximal-segment equivalence. -/
theorem definition73AssembledSegmentPieceEquiv_spec (segment : M.MaximalOvSegment) :
    let edge := hC.cSkeletonEdgeEquivEdge segment
    let piece := hpath.definition73AssembledSegmentPieceEquiv labels presentations hepsilon
      state hC hregular horder hinjective horizon htimes segment
    piece.1.particle = labels (M.lineOfEdge edge) ∧
      piece.1.times = definition73EdgeTimeCell state.2 edge ∧
        piece.1.virtualPhase = state.1 edge :=
  hpath.definition73AssembledEdgePieceEquiv_spec labels presentations hepsilon state
    hC hregular horder hinjective horizon htimes (hC.cSkeletonEdgeEquivEdge segment)

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
