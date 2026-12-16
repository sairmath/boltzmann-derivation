module

public import Boltzmann.Molecule.TrajectoryMaximalPieceThroughTime
public import Boltzmann.Molecule.AssociatedReductionPieceTimeCell
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv
public import Boltzmann.Molecule.AssociatedReductionClockOrigin
public import Boltzmann.Molecule.Definition73AssembledEdgeCellReader
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# Recovering an actual reduction's trajectory on its original local window

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
Definition 3.22, Remark 3.24 and Remark 7.4(1), printed pages 27--28,
32--33 and 64--65. The associated reduction uses its original closed local
window, of duration (ellHi - ellLo + 1) * tau. Its actual represented
pieces supply the local virtual phases and the event correspondence
supplies the local atom times.

At every query in this window, the proved raw-trajectory coverage theorem
gives a genuine global maximal piece of the queried particle. The actual
segment equivalence supplies its original molecular segment. The proved
collision-side bounds put the query in that segment's literal time cell,
and hence in the cell of an actual member edge. The reduction's induced
line/particle equivalence identifies its original line, without matching
an independently chosen label. Both the actual piece and the existing
assembled trajectory then read free transport of the SAME local edge phase.

The second theorem only rewrites these same inputs as the literal inverse
clock transform of the actual absolute edge phases and atom times. It
retains the original query and original local observation window; no
translation equivalence of nonnegative time is asserted.

There are no additional regular-contact, time-injectivity, phase-alignment,
piece-coverage or trajectory-equality premises. Empty lines, all original
edge identities and boundary times are retained. No equality outside the
window, prescribed-dynamics identity, shortened-prefix convention,
input-sign identification or Proposition 7.5 indicator claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The actual normalized trajectory is recovered on its ORIGINAL closed
local window from its actual local edge phases, event times and induced
line/particle equivalence, without any supplied alignment or regularity. -/
theorem eqOn_definition73AssembledTrajectory_localClock :
    Set.EqOn gamma
      (r.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory
        r.lineParticleEquiv r.localClockEdgePhase
        (fun atom ↦ (r.events.eventTime atom : ℝ)))
      (associatedReductionTimeWindow data tau) := by
  have order : ∀ parent child, data.incidence.Parent parent child →
      (r.events.eventTime child : ℝ) < (r.events.eventTime parent : ℝ) := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  intro query queryIn
  funext particle
  obtain ⟨line, rfl⟩ := r.lineParticleEquiv.surjective particle
  obtain ⟨piece, properties, _⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
    gamma (associatedTransportTime data tau) (r.lineParticleEquiv line) query queryIn.2
  obtain ⟨segment, represented⟩ := r.segmentPieceEquiv.surjective piece
  have member : query ∈ (r.segmentPieceEquiv segment).1.times := by
    rw [represented]
    exact properties.2
  obtain ⟨edge, edgeMember, cell⟩ :=
    r.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece segment query member
  have canonical : data.incidence.maximalOvSegmentOf edge = segment :=
    (data.incidence.eq_maximalOvSegmentOf_of_mem segment edgeMember).symm
  have edgeParticle :
      (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
        r.lineParticleEquiv line := by
    rw [canonical, represented]
    exact properties.1
  have owner : data.incidence.lineOfEdge edge = line := by
    apply r.lineParticle_injective
    exact (r.segmentPiece_particle_eq_lineParticle edge).symm.trans edgeParticle
  have actual := r.eq_freeTransport_localClockEdgePhase_of_mem edge (by
    rw [canonical]
    exact member)
  have assembled :=
    r.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      r.lineParticleEquiv r.localClockEdgePhase
      (fun atom ↦ (r.events.eventTime atom : ℝ)) order edge query cell
  rw [edgeParticle] at actual
  rw [owner] at assembled
  exact actual.trans assembled.symm

/-- The same local-window recovery written using the actual inverse clock
equivalence on the COMPLETE original absolute edge/time state. Neither the
local query nor its closed window is shifted or enlarged. -/
theorem eqOn_definition73AssembledTrajectory_absoluteClock_symm :
    Set.EqOn gamma
      (r.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory
        r.lineParticleEquiv
        ((definition73AllEdgeClockOriginMeasurableEquiv r.realClockOrigin).symm
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)).1
        ((definition73AllEdgeClockOriginMeasurableEquiv r.realClockOrigin).symm
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)).2)
      (associatedReductionTimeWindow data tau) := by
  have inverse :
      (definition73AllEdgeClockOriginMeasurableEquiv r.realClockOrigin).symm
          (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) =
        (r.localClockEdgePhase, fun atom ↦ (r.events.eventTime atom : ℝ)) := by
    apply Prod.ext
    · funext edge
      change Kinetic.freeTransport r.realClockOrigin
        (Kinetic.freeTransport (-r.realClockOrigin) (r.localClockEdgePhase edge)) = _
      rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
    · funext atom
      change (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin = _
      exact add_sub_cancel_right _ _
  rw [inverse]
  exact r.eqOn_definition73AssembledTrajectory_localClock

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
