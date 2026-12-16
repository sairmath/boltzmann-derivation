module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.TrajectoryInitialMaximalPiece

/-!
# Particle labels induced by an actual associated reduction

Locked source: arXiv:2408.07818v3, Definitions 3.6--3.8, printed
pages 27--28. The represented maximal ov-segment of each original line's
actual bottom end determines a physical particle. The existing same-line
clause proves that every original edge has exactly this represented owner.

Every physical particle occurs: its genuine global maximal piece through
time zero is in the actual segment equivalence, and the corresponding
nonempty original segment contains an edge. This argument uses the proved
zero-piece construction, not an assumed coverage or bottom-piece alignment.

When the physical particle count is exactly the original line count,
surjectivity and the actual finite identity equivalence imply injectivity.
The resulting equivalence is induced by the reduction itself; it is not
identified with an independently chosen normalized labeling. Empty lines,
time zero and the full original global-piece carrier are retained. No
physical trajectory equality, initial-phase reader or prescribed-flow
identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- The actual physical owner of a line, read from the represented maximal
segment containing its genuine original bottom end. -/
def lineParticle (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (line : data.incidence.Line) : Fin N :=
  (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
    (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle

/-- Every original edge's represented particle is the induced owner of its
original line; the same-line condition is derived from actual edge members. -/
theorem segmentPiece_particle_eq_lineParticle
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) :
    (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
      r.lineParticle (data.incidence.lineOfEdge edge) := by
  apply r.sameLine_sameParticle
  refine ⟨edge, data.incidence.mem_maximalOvSegmentOf edge,
    (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf
      (data.incidence.lineOfEdge edge)).1,
    data.incidence.mem_maximalOvSegmentOf _, ?_⟩
  exact (r.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf
    (data.incidence.lineOfEdge edge)).symm

/-- Every actual particle has an original line: its proved zero-time
maximal piece has a preimage under the actual segment equivalence. -/
theorem lineParticle_surjective
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    Function.Surjective r.lineParticle := by
  intro particle
  obtain ⟨piece, hpiece, _⟩ := existsUnique_maximalTrajectoryLinearPiece_at_zero
    gamma (associatedTransportTime data tau) particle
  obtain ⟨segment, hsegment⟩ := r.segmentPieceEquiv.surjective piece
  obtain ⟨edge, hedge⟩ := segment.nonempty
  have represented : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.existsUnique_maximalOvSegment edge).unique
      (data.incidence.mem_maximalOvSegmentOf edge) hedge
  refine ⟨data.incidence.lineOfEdge edge, ?_⟩
  calc
    r.lineParticle (data.incidence.lineOfEdge edge) =
        (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle :=
      (r.segmentPiece_particle_eq_lineParticle edge).symm
    _ = particle := by rw [represented, hsegment]; exact hpiece.1

/-- With the exact normalized particle count, the actual surjective owner
map is injective. No externally supplied label agreement is required. -/
theorem lineParticle_injective
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    Function.Injective r.lineParticle :=
  (Finite.injective_iff_surjective_of_equiv
    (Identity.equivFin : data.incidence.Line ≃ Fin data.incidence.lineCount)).mpr
      r.lineParticle_surjective

/-- The normalized line/particle equivalence induced by the actual
reduction, not by an independent labeling choice. -/
def lineParticleEquiv
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau) :
    data.incidence.Line ≃ Fin data.incidence.lineCount :=
  Equiv.ofBijective r.lineParticle ⟨r.lineParticle_injective, r.lineParticle_surjective⟩

/-- The constructed equivalence has the literal actual owner map. -/
theorem lineParticleEquiv_apply
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (line : data.incidence.Line) :
    r.lineParticleEquiv line = r.lineParticle line := rfl

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
