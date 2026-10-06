module

public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.Governing

/-!
# Actual prescribed reductions under molecule and trajectory isomorphisms

The full-trajectory Footnote-6 certificate transports at the SAME positive
layer duration and SAME variable terminal.  In particular, the closed terminal
band, the earlier-layer windows, and the final window ending at the actual
terminal are not replaced by an associated fixed-duration horizon.

All segment, event, incidence, order, particle, admissibility, and well-formedness
fields are derived from the complete molecule-data isomorphism and the supplied
all-time trajectory conjugacy.  The zero-layer alternative is transported too.
This does not construct a history-local reduction, remove the outgoing-germ
dependence at the terminal, identify selected oracles, or prove flow conjugacy.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

private def prescribedEventsTransport
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {terminal : ℝ≥0}
    (iso : MoleculeDataIso source target) (h : TrajectoryConjugate gamma gamma' e)
    (events : PrescribedAtomEventCorrespondence source epsilon gamma terminal) :
    PrescribedAtomEventCorrespondence target epsilon gamma' terminal where
  eventTime atom := events.eventTime (iso.incidenceIso.atomEquiv.symm atom)
  collisionEquiv := iso.incidenceIso.collisionAtomEquiv.symm.trans
    (events.collisionEquiv.trans (h.collisionOccurrenceEquiv epsilon))
  overlapEmbedding := iso.incidenceIso.overlapAtomEquiv.symm.toEmbedding.trans
    (events.overlapEmbedding.trans (h.overlapOccurrenceEquiv epsilon).toEmbedding)
  collision_time atom := events.collision_time (iso.incidenceIso.collisionAtomEquiv.symm atom)
  overlap_time atom := events.overlap_time (iso.incidenceIso.overlapAtomEquiv.symm atom)

private theorem prescribedWindow_eq
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (tau terminal : ℝ≥0) (atom : source.incidence.Atom) :
    prescribedLayerTimeWindow target tau terminal
        (target.layers.atomLayer (iso.incidenceIso.atomEquiv atom)) =
      prescribedLayerTimeWindow source tau terminal (source.layers.atomLayer atom) := by
  unfold prescribedLayerTimeWindow layerTimeWindow
  rw [iso.atomLayer_map atom, ← iso.ellHi_eq]

/-- Transport a genuine variable-terminal prescribed reduction, deriving every
target field and preserving Footnote 6's full closed-band convention. -/
def PrescribedTopologicalReduction.isoTransport
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau terminal : ℝ≥0}
    (iso : MoleculeDataIso source target) (h : TrajectoryConjugate gamma gamma' e)
    (reduction : PrescribedTopologicalReduction source epsilon gamma tau terminal) :
    PrescribedTopologicalReduction target epsilon gamma' tau terminal where
  dimension_at_least_two := reduction.dimension_at_least_two
  firstLayer_eq_one := iso.ellLo_eq.symm.trans reduction.firstLayer_eq_one
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  terminal_in_band := by
    unfold InPrescribedTerminalBand
    rw [← iso.ellHi_eq]
    exact reduction.terminal_in_band
  moleculeWellFormed := iso.wellFormed reduction.moleculeWellFormed
  trajectoryAdmissible := h.admissibleTrajectoryOn_map reduction.trajectoryAdmissible
  segmentPieceEquiv := iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
    (reduction.segmentPieceEquiv.trans h.maximalPieceEquiv)
  events := prescribedEventsTransport iso h reduction.events
  collision_incidence := by
    intro atom segment side hincidence
    have hsource := reduction.collision_incidence
      (iso.incidenceIso.collisionAtomEquiv.symm atom)
      (iso.incidenceIso.cSkeletonEdgeEquiv.symm segment) side
      (iso.incidenceIso.symm.incidentAtOnSide_map hincidence)
    exact ⟨hsource.1, (h.participates_iff epsilon _ _).mp hsource.2⟩
  overlap_incidence := by
    intro atom segment side hincidence
    have hsource := reduction.overlap_incidence
      (iso.incidenceIso.overlapAtomEquiv.symm atom)
      (iso.incidenceIso.cSkeletonEdgeEquiv.symm segment) side
      (iso.incidenceIso.symm.incidentAtOnSide_map hincidence)
    exact ⟨hsource.1, Sym2.mem_map.mpr ⟨_, hsource.2, rfl⟩⟩
  parent_time_order := by
    intro parent child hparent
    exact reduction.parent_time_order (iso.incidenceIso.symm.parent hparent)
  sameLine_sameParticle := by
    rintro first second ⟨firstEdge, hfirst, secondEdge, hsecond, hline⟩
    have hsourceLine :
        (iso.incidenceIso.cSkeletonEdgeEquiv.symm first).BelongToSameLine
          (iso.incidenceIso.cSkeletonEdgeEquiv.symm second) := by
      refine ⟨iso.incidenceIso.edgeEquiv.symm firstEdge, ?_,
        iso.incidenceIso.edgeEquiv.symm secondEdge, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨firstEdge, hfirst, rfl⟩
      · exact Finset.mem_map.mpr ⟨secondEdge, hsecond, rfl⟩
      · exact (iso.incidenceIso.symm.lineOfEdge_map firstEdge).trans
          ((congrArg iso.incidenceIso.lineEquiv.symm hline).trans
            (iso.incidenceIso.symm.lineOfEdge_map secondEdge).symm)
    exact congrArg e (reduction.sameLine_sameParticle _ _ hsourceLine)
  layer_time := by
    intro atom
    have hwindow := prescribedWindow_eq iso tau terminal
      (iso.incidenceIso.atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at hwindow
    change reduction.events.eventTime (iso.incidenceIso.atomEquiv.symm atom) ∈ _
    rw [hwindow]
    exact reduction.layer_time (iso.incidenceIso.atomEquiv.symm atom)

/-- Each corresponding atom keeps its exact event time, including events at
the closed terminal boundary. -/
theorem PrescribedTopologicalReduction.isoTransport_eventTime
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau terminal : ℝ≥0}
    (iso : MoleculeDataIso source target) (h : TrajectoryConjugate gamma gamma' e)
    (reduction : PrescribedTopologicalReduction source epsilon gamma tau terminal)
    (atom : source.incidence.Atom) :
    (reduction.isoTransport iso h).events.eventTime (iso.incidenceIso.atomEquiv atom) =
      reduction.events.eventTime atom := by
  change reduction.events.eventTime
    (iso.incidenceIso.atomEquiv.symm (iso.incidenceIso.atomEquiv atom)) = _
  rw [Equiv.symm_apply_apply]

/-- The genuine zero-layer alternative transports at the same tau and terminal;
absence of collisions and exact line-to-piece ownership are both preserved. -/
def ZeroLayerPrescribedTopologicalReduction.trajectoryTransport
    {d n n' : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau terminal : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e)
    (reduction : ZeroLayerPrescribedTopologicalReduction epsilon gamma tau terminal) :
    ZeroLayerPrescribedTopologicalReduction epsilon gamma' tau terminal where
  dimension_at_least_two := reduction.dimension_at_least_two
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  terminal_in_band := reduction.terminal_in_band
  trajectoryAdmissible := h.admissibleTrajectoryOn_map reduction.trajectoryAdmissible
  noCollision := ⟨fun event => reduction.noCollision.false
    ((h.collisionOccurrenceEquiv epsilon).symm event)⟩
  linePieceEquiv := e.symm.trans (reduction.linePieceEquiv.trans h.maximalPieceEquiv)
  linePiece_particle := by
    intro particle
    change e (reduction.linePieceEquiv (e.symm particle)).1.particle = particle
    rw [reduction.linePiece_particle, e.apply_symm_apply]

end

end Boltzmann.Molecule
