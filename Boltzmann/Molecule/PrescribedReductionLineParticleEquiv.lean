module

public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.TrajectoryInitialMaximalPiece

/-!
# Physical particle labels induced by an actual prescribed reduction

Locked source: arXiv:2408.07818v3, Definitions 3.6--3.8 and 3.17,
including COMPLETE Footnote 6, printed pages 27--30. The actual maximal
ov-segment containing each original line's bottom end determines its
physical owner. The prescribed reduction's same-line clause proves that
every original edge has that SAME owner.

Surjectivity uses the proved genuine GLOBAL maximal piece through zero for
each physical particle, its preimage under the actual segment equivalence,
and an actual edge in that nonempty segment. Neither a bottom-piece alignment
nor external label agreement is assumed. The given terminal horizon remains
literal throughout; no auxiliary layer width or horizon replacement occurs.

For the exact normalized particle count, finite surjectivity gives
injectivity and hence a line/particle equivalence induced by this reduction.
All particles, including isolated original lines, are retained. No trajectory
identity, new prescribed reduction, history oracle, zero-band convention,
measurability or almost-everywhere claim is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.PrescribedTopologicalReduction

open Classical Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau terminal : ℝ≥0}

/-- Read a line's actual physical owner from the represented maximal segment
of its genuine bottom end, without choosing an independent labeling. -/
def lineParticle (r : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (line : data.incidence.Line) : Fin N :=
  (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf
    (r.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle

/-- Every original edge is represented by the physical owner of its SAME
original line, using the actual same-line reduction field. -/
theorem segmentPiece_particle_eq_lineParticle
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal)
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

/-- Every physical particle occurs in the reduction: its genuine global
maximal piece containing zero has an actual nonempty segment preimage. -/
theorem lineParticle_surjective
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    Function.Surjective r.lineParticle := by
  intro particle
  obtain ⟨piece, hpiece, _⟩ := existsUnique_maximalTrajectoryLinearPiece_at_zero
    gamma terminal particle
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

/-- The exact normalized count turns proved surjectivity into injectivity,
using the original finite line-identity equivalence. -/
theorem lineParticle_injective
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    Function.Injective r.lineParticle :=
  (Finite.injective_iff_surjective_of_equiv
    (Identity.equivFin : data.incidence.Line ≃ Fin data.incidence.lineCount)).mpr
      r.lineParticle_surjective

/-- Actual normalized physical labeling induced by the prescribed reduction. -/
def lineParticleEquiv
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal) :
    data.incidence.Line ≃ Fin data.incidence.lineCount :=
  Equiv.ofBijective r.lineParticle ⟨r.lineParticle_injective, r.lineParticle_surjective⟩

/-- The constructed equivalence has the literal represented-particle reader. -/
theorem lineParticleEquiv_apply
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : PrescribedTopologicalReduction data epsilon gamma tau terminal)
    (line : data.incidence.Line) :
    r.lineParticleEquiv line = r.lineParticle line := rfl

end

end Boltzmann.Molecule.PrescribedTopologicalReduction
