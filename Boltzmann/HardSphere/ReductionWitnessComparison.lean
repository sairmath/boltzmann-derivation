import Boltzmann.HardSphere.InteractionIndicators
import Boltzmann.Molecule.AssociatedReductionAdjacency
import Boltzmann.Molecule.ODeletionCSkeleton

/-!
# Comparison of reduction witnesses along one particle line

Two topological reductions of one C-molecule over one trajectory assign
the same piece to every edge of a traversed line.  Matching particle
lines pins each assigned piece's particle to the line, so the two
per-line piece lists enumerate exactly the maximal pieces of that
particle; both lists are duplicate-free and sorted by the strict piece
order, hence equal, and the assignments agree edgewise.  This is the
per-line core of Remark 3.9's uniqueness of C-molecule reductions.

Everything here is proved; no boundary is consumed.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {M : Definition53OneLayerCMolecule N ell}
  {gamma : RawTrajectory d M.data.incidence.lineCount}

/-- Every maximal piece on a line's particle coordinate is assigned to
some edge of that line: the segment equivalence is onto and matching
particle lines identifies the owner. -/
theorem definition53Reduction_piece_coverage
    {reduction : AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (piece : MaximalTrajectoryLinearPiece gamma
      (associatedTransportTime M.data tau))
    {line : M.data.incidence.Line}
    (hparticle : piece.1.particle = Identity.equivFin line) :
    ∃ edge : M.data.incidence.Edge,
      M.data.incidence.lineOfEdge edge = line ∧
        reduction.segmentPieceEquiv
          (M.data.incidence.maximalOvSegmentOf edge) = piece := by
  obtain ⟨segment, hsegment⟩ := reduction.segmentPieceEquiv.surjective piece
  obtain ⟨edge, hedgemem⟩ := segment.nonempty
  have hsegeq : M.data.incidence.maximalOvSegmentOf edge = segment :=
    (M.data.incidence.eq_maximalOvSegmentOf_of_mem segment hedgemem).symm
  refine ⟨edge, ?_, by rw [hsegeq, hsegment]⟩
  have hvalue := hmatch edge
  rw [hsegeq, hsegment] at hvalue
  exact (Identity.equivFin.injective
    (hparticle.symm.trans hvalue)).symm

/-- Membership in the per-line piece list is exactly carrying the line's
particle coordinate. -/
theorem definition53Reduction_mem_walkPieces_iff
    {reduction : AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    {incoming top : M.data.incidence.Edge}
    {startAtom : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal incoming startAtom top)
    {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge incoming = line)
    (hcover : walk.edges.toFinset = M.data.incidence.edgesOfLine line)
    (piece : MaximalTrajectoryLinearPiece gamma
      (associatedTransportTime M.data tau)) :
    piece ∈ walk.edges.map (fun edge => reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge)) ↔
      piece.1.particle = Identity.equivFin line := by
  constructor
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨edge, hedge, rfl⟩
    rw [hmatch edge]
    exact congrArg Identity.equivFin
      (walk.lineOfEdge_eq_of_mem_edges howner hedge)
  · intro hparticle
    obtain ⟨edge, hline, hpiece⟩ :=
      definition53Reduction_piece_coverage hmatch piece hparticle
    have hedge : edge ∈ walk.edges := by
      rw [← List.mem_toFinset, hcover, M.data.incidence.mem_edgesOfLine]
      exact hline
    exact List.mem_map.mpr ⟨edge, hedge, hpiece⟩

/-- Two matching reductions produce the same per-line piece list: both
lists are duplicate-free, sorted by the strict piece order, and enumerate
exactly the maximal pieces on the line's particle coordinate. -/
theorem definition53Reduction_walkPieces_eq
    {reduction reduction' :
      AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (hmatch' : Definition53ReductionMatchesParticleLines M reduction')
    {incoming top : M.data.incidence.Edge}
    {startAtom : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal incoming startAtom top)
    {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge incoming = line)
    (hcover : walk.edges.toFinset = M.data.incidence.edgesOfLine line) :
    walk.edges.map (fun edge => reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge)) =
      walk.edges.map (fun edge => reduction'.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge)) := by
  classical
  haveI : Std.Antisymm (MaximalTrajectoryLinearPiece.Below
      (gamma := gamma)
      (horizon := associatedTransportTime M.data tau)) :=
    ⟨fun _ _ h h' => h.antisymm h'⟩
  have hperm := List.perm_of_nodup_nodup_toFinset_eq
    (reduction.walkPieces_nodup M.isCMolecule walk)
    (reduction'.walkPieces_nodup M.isCMolecule walk)
    (Finset.ext fun piece => by
      rw [List.mem_toFinset, List.mem_toFinset,
        definition53Reduction_mem_walkPieces_iff hmatch walk howner hcover,
        definition53Reduction_mem_walkPieces_iff hmatch' walk howner
          hcover])
  exact List.Perm.eq_of_pairwise'
    (reduction.walkPieces_pairwise M.isCMolecule walk)
    (reduction'.walkPieces_pairwise M.isCMolecule walk) hperm

/-- Two matching reductions assign the same piece to every edge of a
traversed line. -/
theorem definition53Reduction_piece_eq
    {reduction reduction' :
      AssociatedTopologicalReduction M.data epsilon gamma tau}
    (hmatch : Definition53ReductionMatchesParticleLines M reduction)
    (hmatch' : Definition53ReductionMatchesParticleLines M reduction')
    {incoming top : M.data.incidence.Edge}
    {startAtom : M.data.incidence.Atom}
    (walk : M.data.incidence.LineTraversal incoming startAtom top)
    {line : M.data.incidence.Line}
    (howner : M.data.incidence.lineOfEdge incoming = line)
    (hcover : walk.edges.toFinset = M.data.incidence.edgesOfLine line)
    {edge : M.data.incidence.Edge} (hedge : edge ∈ walk.edges) :
    reduction.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) =
      reduction'.segmentPieceEquiv
        (M.data.incidence.maximalOvSegmentOf edge) :=
  List.map_eq_map_iff.mp
    (definition53Reduction_walkPieces_eq hmatch hmatch' walk howner hcover)
    edge hedge

end

end Boltzmann.HardSphere
