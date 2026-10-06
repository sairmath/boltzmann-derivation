module

public import Boltzmann.Molecule.TopologicalReduction
public import Mathlib.Data.Setoid.Basic

/-!
# Physical particle ownership of the lines in a topological reduction

The particle of an edge is read from the genuinely corresponding maximal
trajectory piece. Definition 3.8 makes this assignment constant on every
fiber of `lineOfEdge`, so it descends through that map's kernel quotient.
The certified bottom edge selects a representative only after descent; the
evaluation and uniqueness lemmas show that no representative choice matters.

This constructs a map, not an assumed line/particle equivalence. Its range
is exactly the particles carried by the represented global maximal pieces,
including the endpoint germs in the existing reduction convention. Neither
injectivity nor existence of a maximal piece for every particle is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.TopologicalReduction

open Boltzmann.HardSphere
open scoped NNReal

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- The physical particle of the actual maximal piece representing an edge. -/
def edgePieceParticle (reduction : TopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) : Fin N :=
  (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle

/-- Particle ownership is constant on the genuine line fibers. -/
theorem edgePieceParticle_eq_of_sameLine
    (reduction : TopologicalReduction data epsilon gamma tau)
    {first second : data.incidence.Edge}
    (same : data.incidence.lineOfEdge first = data.incidence.lineOfEdge second) :
    reduction.edgePieceParticle first = reduction.edgePieceParticle second := by
  apply reduction.sameLine_sameParticle
  exact ⟨first, data.incidence.mem_maximalOvSegmentOf first,
    second, data.incidence.mem_maximalOvSegmentOf second, same⟩

private def particleOnLineClass (reduction : TopologicalReduction data epsilon gamma tau) :
    Quotient (Setoid.ker data.incidence.lineOfEdge) → Fin N :=
  Quotient.lift reduction.edgePieceParticle
    (fun _ _ same => reduction.edgePieceParticle_eq_of_sameLine same)

/-- Physical particle ownership descended through the line kernel quotient. -/
def lineParticle (reduction : TopologicalReduction data epsilon gamma tau)
    (line : data.incidence.Line) : Fin N :=
  reduction.particleOnLineClass
    (Quotient.mk (Setoid.ker data.incidence.lineOfEdge)
      (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)

/-- Evaluating the descended map at any edge recovers its actual piece particle. -/
theorem lineParticle_lineOfEdge
    (reduction : TopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) :
    reduction.lineParticle (data.incidence.lineOfEdge edge) =
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle := by
  change reduction.edgePieceParticle
    (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf
      (data.incidence.lineOfEdge edge)).1 = reduction.edgePieceParticle edge
  exact reduction.edgePieceParticle_eq_of_sameLine
    (reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _)

/-- Any representative edge of a segment gives its corresponding physical particle. -/
theorem lineParticle_eq_pieceParticle_of_mem
    (reduction : TopologicalReduction data epsilon gamma tau)
    (segment : data.incidence.MaximalOvSegment) (edge : data.incidence.Edge)
    (member : edge ∈ segment.1) :
    reduction.lineParticle (data.incidence.lineOfEdge edge) =
      (reduction.segmentPieceEquiv segment).1.particle := by
  rw [reduction.lineParticle_lineOfEdge]
  have same : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) member
  rw [same]

/-- Any assignment with the actual edge evaluation law equals the descended map. -/
theorem lineParticle_unique
    (reduction : TopologicalReduction data epsilon gamma tau)
    (assignment : data.incidence.Line → Fin N)
    (compatible : ∀ edge : data.incidence.Edge,
      assignment (data.incidence.lineOfEdge edge) = reduction.edgePieceParticle edge) :
    assignment = reduction.lineParticle := by
  funext line
  let edge := (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
  have owner : data.incidence.lineOfEdge edge = line :=
    reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
  rw [← owner]
  exact (compatible edge).trans (reduction.lineParticle_lineOfEdge edge).symm

/-- Every genuinely represented maximal piece has a line with its particle. -/
theorem exists_lineParticle_eq_of_maximalPiece
    (reduction : TopologicalReduction data epsilon gamma tau)
    (piece : MaximalTrajectoryLinearPiece gamma (reductionHorizon data tau)) :
    ∃ line : data.incidence.Line, reduction.lineParticle line = piece.1.particle := by
  obtain ⟨segment, rfl⟩ := reduction.segmentPieceEquiv.surjective piece
  obtain ⟨edge, member⟩ := segment.nonempty
  exact ⟨data.incidence.lineOfEdge edge,
    reduction.lineParticle_eq_pieceParticle_of_mem segment edge member⟩

/-- The exact range is the physical particles represented by maximal pieces;
no all-particle surjectivity or bijectivity premise is introduced. -/
theorem range_lineParticle
    (reduction : TopologicalReduction data epsilon gamma tau) :
    Set.range reduction.lineParticle =
      Set.range (fun piece : MaximalTrajectoryLinearPiece gamma (reductionHorizon data tau) =>
        piece.1.particle) := by
  ext particle
  constructor
  · rintro ⟨line, rfl⟩
    let edge := (reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
    refine ⟨reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge), ?_⟩
    have owner : data.incidence.lineOfEdge edge = line :=
      reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line
    exact ((reduction.lineParticle_lineOfEdge edge).symm.trans
      (congrArg reduction.lineParticle owner))
  · rintro ⟨piece, rfl⟩
    exact reduction.exists_lineParticle_eq_of_maximalPiece piece

end Boltzmann.Molecule.TopologicalReduction
