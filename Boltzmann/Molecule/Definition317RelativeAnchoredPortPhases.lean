module

public import Boltzmann.Molecule.Definition317RelativeAnchoredLineClocks
public import Boltzmann.Molecule.TrajectoryPiecePrefixVirtualPhase
public import Boltzmann.Molecule.AssociatedReductionVirtualPhases

/-!
# Actual local-clock phases at every port of an earlier-anchored atom

The same original atom identity and clock give same-side physical piece
germs strictly inside the shared original history. Full physical line
coherence identifies the particles. Therefore EACH retained port at that
atom reads the SAME original local-clock edge phase, on either side and
even on the atom's other particle line. Both incoming and outgoing germs
are used literally; the terminal incoming convention remains unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition317RelativeAnchoredPortPhases
open Classical Boltzmann.HardSphere MeasureTheory
open Definition317RelativeAnchoredLineClocks Definition317RelativeActualPrefixEvents
open scoped NNReal
noncomputable section

private theorem candidate_port_particle
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon gamma tau query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (port : RetainedSubmoleculePort ambient completed) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (relative.submoleculeRealization.edgeEquiv port.edge).1)).1.particle =
      labels (ambient.incidence.lineOfEdge (ambient.incidence.portEdge port.1)) := by
  let edge := (relative.submoleculeRealization.edgeEquiv port.edge).1
  have first := candidate.isCMolecule.orientedCSkeletonEdge_firstEdge
    candidate.reduction.moleculeWellFormed.linePathWellFormed (candidate.data.incidence.maximalOvSegmentOf edge)
  have representative : candidate.isCMolecule.cSkeletonEdgeRepresentative
      (candidate.data.incidence.maximalOvSegmentOf edge) = edge :=
    candidate.isCMolecule.cSkeletonEdgeEquivEdge.apply_symm_apply edge
  have particle := relative.lineRealization.particleLabel_map (candidate.data.incidence.maximalOvSegmentOf edge)
  rw [first, representative] at particle
  have owner := (relative.atomIncidentLine_map
      (relative.submoleculeRealization.edgeEquiv port.edge).line).trans
    (relative.submoleculeRealization.lineOfEdge_map port.edge)
  exact particle.trans (congrArg labels owner)

/-- EVERY retained port at an atom lying on an earlier-anchored line has
its SAME original local-clock edge phase. The port may lie on either of
that atom's lines, and may be incoming or outgoing; all particle, time and
side-germ agreements are derived from actual geometry and original history. -/
theorem actual_local_phase_at_anchored_atom_port
    {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
    {labels : NormalizedLineLabeling ambient.incidence}
    {gamma : RawTrajectory d ambient.incidence.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma)
    {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
    {completed : AtomSubmolecule ambient}
    (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (onlyC : ambient.IsCMolecule) (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (named : whole.lineParticleEquiv = labels)
    (anchorLine : ambient.incidence.Line) (earlyAtom : ambient.incidence.Atom)
    (earlyOnLine : ambient.incidence.AtomOnLine earlyAtom anchorLine)
    (early : (ambient.layers.atomLayer earlyAtom).1 - ambient.layers.bounds.ellLo + 1 <
      candidate.data.layers.bounds.ellHi)
    (port : RetainedSubmoleculePort ambient completed)
    (atomOnLine : ambient.incidence.AtomOnLine port.atom.1 anchorLine) :
    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
      (relative.submoleculeRealization.edgeEquiv port.edge).1)).1.virtualPhase =
      whole.localClockEdgePhase (ambient.incidence.portEdge port.1) := by
  let realization := relative.submoleculeRealization
  let candidatePiece := (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
    (realization.edgeEquiv port.edge).1)).1
  let originalPiece := (whole.segmentPieceEquiv (ambient.incidence.maximalOvSegmentOf
    (ambient.incidence.portEdge port.1))).1
  let side := ambient.incidence.portSide port.1
  have identityAndClock := actual_identity_and_clock_on_early_line admissible relative whole onlyC bounded
    domain named anchorLine earlyAtom earlyOnLine early port.atom atomOnLine
  have inside : whole.events.eventTime port.atom.1 < query := by
    have member := (atomEquivActualCompleted admissible relative whole onlyC bounded port.atom).2
    rw [identityAndClock.1] at member
    simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
      Finset.mem_univ, true_and] using member
  have originalIncidence : ambient.incidence.EdgeAtAtomOnSide port.atom.1 side
      (ambient.incidence.portEdge port.1) :=
    (ambient.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port.1, rfl, rfl, rfl⟩
  have candidateIncidence := realization.edgeAtAtomOnSide_map port.atom side port.edge originalIncidence
  have originalGerm : originalPiece.ApproachesTimeFromSide side (whole.events.eventTime port.atom.1) := by
    rw [whole.events.collision_time ⟨port.atom.1, onlyC port.atom.1⟩]
    exact (whole.collision_incidence ⟨port.atom.1, onlyC port.atom.1⟩
      (ambient.incidence.maximalOvSegmentOf (ambient.incidence.portEdge port.1)) side
      ⟨ambient.incidence.portEdge port.1, ambient.incidence.mem_maximalOvSegmentOf _, originalIncidence⟩).1
  have candidateGerm : candidatePiece.ApproachesTimeFromSide side (whole.events.eventTime port.atom.1) := by
    rw [← identityAndClock.2, candidate.reduction.events.collision_time
      ⟨realization.atomEquiv port.atom, candidate.isCMolecule _⟩]
    exact (candidate.reduction.collision_incidence ⟨realization.atomEquiv port.atom, candidate.isCMolecule _⟩
      (candidate.data.incidence.maximalOvSegmentOf (realization.edgeEquiv port.edge).1) side
      ⟨(realization.edgeEquiv port.edge).1, candidate.data.incidence.mem_maximalOvSegmentOf _, candidateIncidence⟩).1
  have sameParticle : candidatePiece.particle = originalPiece.particle := by
    have candidateParticle := candidate_port_particle relative port
    have originalParticle := whole.segmentPiece_particle_eq_lineParticle
      (ambient.incidence.portEdge port.1)
    change originalPiece.particle = whole.lineParticleEquiv
      (ambient.incidence.lineOfEdge (ambient.incidence.portEdge port.1)) at originalParticle
    rw [named] at originalParticle
    exact candidateParticle.trans originalParticle.symm
  exact candidatePiece.virtualPhase_eq_of_same_side_closed_history originalPiece
    (fun time before => by
      funext particle
      simp only [historyFreeContinuation, dite_eq_left before, restrictTrajectory])
    sameParticle inside side candidateGerm originalGerm

/-- ONE original physical-input conull set fixes all retained port phases
at every atom on an earlier-anchored line, for all actual C-reductions,
admissible trajectories, bounded queries and arbitrary relative candidates. -/
theorem ae_actualReduction_anchored_port_phases
    {d : ℕ} {ambient : MoleculeData} (wf : ambient.WellFormed) (onlyC : ambient.IsCMolecule)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d ambient.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d ambient.incidence.lineCount)
        (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1),
        gamma 0 = initial → AdmissibleTrajectory epsilon gamma →
          ∀ query : ℝ≥0, query ≤ associatedTransportTime ambient tau.1 →
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query)
              (completed : AtomSubmolecule ambient)
              (relative : CompletedPrescribedCandidateSubmoleculeRealization whole.lineParticleEquiv candidate completed)
              (line : ambient.incidence.Line) (earlyAtom : ambient.incidence.Atom),
              ambient.incidence.AtomOnLine earlyAtom line →
              (ambient.layers.atomLayer earlyAtom).1 - ambient.layers.bounds.ellLo + 1 <
                candidate.data.layers.bounds.ellHi →
              ∀ port : RetainedSubmoleculePort ambient completed,
                ambient.incidence.AtomOnLine port.atom.1 line →
                (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
                  (relative.submoleculeRealization.edgeEquiv port.edge).1)).1.virtualPhase =
                    whole.localClockEdgePhase (ambient.incidence.portEdge port.1) := by
  filter_upwards [wf.parentAcyclic.definition73AtomLinearization.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed wf.definition73AtomBranchPresentationFamily hd positive tau] with initial generic
  intro gamma whole initialized admissible query bounded candidate completed relative line earlyAtom earlyOn early port onLine
  exact actual_local_phase_at_anchored_atom_port admissible relative whole onlyC bounded
    (generic gamma whole initialized).2.1 rfl line earlyAtom earlyOn early port onLine

end
end Boltzmann.Molecule.Definition317RelativeAnchoredPortPhases
