module

public import Boltzmann.HardSphere.ExactClusterRecollisionIsomorphism
public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Transport of a topological reduction along an isomorphism

A molecule-data isomorphism together with a trajectory conjugation
carries an associated topological reduction from one carrier to the
other: segments correspond by the exact incidence renaming, pieces by
the conjugation, events by the transported correspondence, and every
incidence, order, and layer clause transfers along the value-preserving
equivalences.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

@[simp]
theorem maximalPieceHorizonCast_times {d n : ℕ} {gamma : RawTrajectory d n}
    {T T' : ℝ≥0} (h : T = T')
    (piece : MaximalTrajectoryLinearPiece gamma T) :
    ((maximalPieceHorizonCast h) piece).1.times = piece.1.times := by
  subst h
  rfl

@[simp]
theorem maximalPieceHorizonCast_particle {d n : ℕ}
    {gamma : RawTrajectory d n} {T T' : ℝ≥0} (h : T = T')
    (piece : MaximalTrajectoryLinearPiece gamma T) :
    ((maximalPieceHorizonCast h) piece).1.particle = piece.1.particle := by
  subst h
  rfl

/-- Collision participation transfers along a trajectory conjugation. -/
theorem TrajectoryConjugate.participates_iff
    {d n n' : ℕ} {gamma : RawTrajectory d n}
    {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (i : Fin n) :
    ParticleParticipatesInCollisionAt epsilon gamma t i ↔
      ParticleParticipatesInCollisionAt epsilon gamma' t (e i) := by
  constructor
  · rintro ⟨other, omega, hpair⟩
    exact ⟨e other, omega,
      (h.collisionAtPair_iff epsilon t i other omega).mp hpair⟩
  · rintro ⟨other, omega, hpair⟩
    refine ⟨e.symm other, omega, ?_⟩
    rw [h.collisionAtPair_iff epsilon t i (e.symm other) omega,
      e.apply_symm_apply]
    exact hpair

/-- The layer time windows of isomorphic carriers coincide at
corresponding layers. -/
theorem associatedLayerTimeWindow_eq
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (tau : ℝ≥0) (atom : source.incidence.Atom) :
    associatedLayerTimeWindow target tau
        (target.layers.atomLayer (iso.incidenceIso.atomEquiv atom)) =
      associatedLayerTimeWindow source tau
        (source.layers.atomLayer atom) := by
  unfold associatedLayerTimeWindow
  rw [iso.atomLayer_map atom, ← iso.bounds_eq]

/-- Transport an associated topological reduction along a molecule-data
isomorphism and a trajectory conjugation; well-formedness of the target
carrier is supplied by its own certificate. -/
def AssociatedTopologicalReduction.isoTransport
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso source target)
    (h : TrajectoryConjugate gamma gamma' e)
    (hwf : target.WellFormed)
    (reduction : AssociatedTopologicalReduction source epsilon gamma tau) :
    AssociatedTopologicalReduction target epsilon gamma' tau where
  dimension_at_least_two := reduction.dimension_at_least_two
  lowestLayerPositive := by
    rw [← iso.bounds_eq]
    exact reduction.lowestLayerPositive
  epsilon_pos := reduction.epsilon_pos
  tau_pos := reduction.tau_pos
  moleculeWellFormed := hwf
  trajectoryAdmissible := by
    have hwindow : associatedReductionTimeWindow source tau =
        associatedReductionTimeWindow target tau := by
      unfold associatedReductionTimeWindow
      rw [associatedTransportTime_eq_of_bounds iso.bounds_eq]
    rw [← hwindow]
    exact h.admissibleTrajectoryOn_map reduction.trajectoryAdmissible
  segmentPieceEquiv :=
    iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
      (reduction.segmentPieceEquiv.trans
        (h.maximalPieceEquiv.trans
          (maximalPieceHorizonCast
            (associatedTransportTime_eq_of_bounds iso.bounds_eq tau))))
  events := reduction.events.isoTransport iso h
  collision_incidence := by
    rintro atom segment side ⟨edge, hmem, hincidence⟩
    have hmemSource :
        iso.incidenceIso.edgeEquiv.symm edge ∈
          (iso.incidenceIso.cSkeletonEdgeEquiv.symm segment).1 := by
      rw [← iso.incidenceIso.mem_cSkeletonEdgeEquiv_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hmem
    have hincidenceSource :
        source.incidence.EdgeAtAtomOnSide
          (iso.incidenceIso.atomEquiv.symm atom.1) side
          (iso.incidenceIso.edgeEquiv.symm edge) := by
      rw [← iso.incidenceIso.edgeAtAtomOnSide_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hincidence
    have hsource := reduction.collision_incidence
      (iso.incidenceIso.collisionAtomEquiv.symm atom)
      (iso.incidenceIso.cSkeletonEdgeEquiv.symm segment) side
      ⟨iso.incidenceIso.edgeEquiv.symm edge, hmemSource,
        hincidenceSource⟩
    refine ⟨?_, ?_⟩
    · show TrajectoryLinearPiece.ApproachesTimeFromSide _ side _
      have htimes :
          ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
            (reduction.segmentPieceEquiv.trans
              (h.maximalPieceEquiv.trans
                (maximalPieceHorizonCast
                  (associatedTransportTime_eq_of_bounds
                    iso.bounds_eq tau))))) segment).1.times =
            (reduction.segmentPieceEquiv
              (iso.incidenceIso.cSkeletonEdgeEquiv.symm
                segment)).1.times := by
        simp [Equiv.trans_apply]
      unfold TrajectoryLinearPiece.ApproachesTimeFromSide
      rw [htimes]
      exact hsource.1
    · have hparticle :
          ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
            (reduction.segmentPieceEquiv.trans
              (h.maximalPieceEquiv.trans
                (maximalPieceHorizonCast
                  (associatedTransportTime_eq_of_bounds
                    iso.bounds_eq tau))))) segment).1.particle =
            e (reduction.segmentPieceEquiv
              (iso.incidenceIso.cSkeletonEdgeEquiv.symm
                segment)).1.particle := by
        simp [Equiv.trans_apply]
      rw [hparticle]
      exact (h.participates_iff epsilon _ _).mp hsource.2
  overlap_incidence := by
    rintro atom segment side ⟨edge, hmem, hincidence⟩
    have hmemSource :
        iso.incidenceIso.edgeEquiv.symm edge ∈
          (iso.incidenceIso.cSkeletonEdgeEquiv.symm segment).1 := by
      rw [← iso.incidenceIso.mem_cSkeletonEdgeEquiv_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hmem
    have hincidenceSource :
        source.incidence.EdgeAtAtomOnSide
          (iso.incidenceIso.atomEquiv.symm atom.1) side
          (iso.incidenceIso.edgeEquiv.symm edge) := by
      rw [← iso.incidenceIso.edgeAtAtomOnSide_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hincidence
    have hsource := reduction.overlap_incidence
      (iso.incidenceIso.overlapAtomEquiv.symm atom)
      (iso.incidenceIso.cSkeletonEdgeEquiv.symm segment) side
      ⟨iso.incidenceIso.edgeEquiv.symm edge, hmemSource,
        hincidenceSource⟩
    refine ⟨?_, ?_⟩
    · show TrajectoryLinearPiece.ApproachesTimeFromSide _ side _
      have htimes :
          ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
            (reduction.segmentPieceEquiv.trans
              (h.maximalPieceEquiv.trans
                (maximalPieceHorizonCast
                  (associatedTransportTime_eq_of_bounds
                    iso.bounds_eq tau))))) segment).1.times =
            (reduction.segmentPieceEquiv
              (iso.incidenceIso.cSkeletonEdgeEquiv.symm
                segment)).1.times := by
        simp [Equiv.trans_apply]
      unfold TrajectoryLinearPiece.ApproachesTimeFromSide
      rw [htimes]
      exact hsource.1
    · have hparticle :
          ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
            (reduction.segmentPieceEquiv.trans
              (h.maximalPieceEquiv.trans
                (maximalPieceHorizonCast
                  (associatedTransportTime_eq_of_bounds
                    iso.bounds_eq tau))))) segment).1.particle =
            e (reduction.segmentPieceEquiv
              (iso.incidenceIso.cSkeletonEdgeEquiv.symm
                segment)).1.particle := by
        simp [Equiv.trans_apply]
      rw [hparticle]
      show (reduction.events.isoTransport iso
          h).overlapEmbedding atom |>.pair.Mem _
      have hpairvalue :
          ((reduction.events.isoTransport iso
            h).overlapEmbedding atom).pair =
            Sym2.map e ((reduction.events.overlapEmbedding
              (iso.incidenceIso.overlapAtomEquiv.symm atom)).pair) :=
        rfl
      rw [hpairvalue]
      have hmemPair := hsource.2
      refine Sym2.ind (fun a b hmem => ?_)
        ((reduction.events.overlapEmbedding
          (iso.incidenceIso.overlapAtomEquiv.symm atom)).pair) hmemPair
      rw [Sym2.map_mk] at *
      rcases Sym2.mem_iff.mp hmem with rfl | rfl
      · exact Sym2.mem_iff.mpr (Or.inl rfl)
      · exact Sym2.mem_iff.mpr (Or.inr rfl)
  parent_time_order := by
    intro parent child hparent
    have hsourceParent : source.incidence.Parent
        (iso.incidenceIso.atomEquiv.symm parent)
        (iso.incidenceIso.atomEquiv.symm child) := by
      rcases hparent with ⟨edge, hvia⟩
      refine ⟨iso.incidenceIso.edgeEquiv.symm edge, ?_⟩
      rw [← iso.incidenceIso.parentVia_iff, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hvia
    exact reduction.parent_time_order hsourceParent
  sameLine_sameParticle := by
    rintro first second ⟨firstEdge, hfirstMem, secondEdge, hsecondMem,
      hline⟩
    have hfirstSource :
        iso.incidenceIso.edgeEquiv.symm firstEdge ∈
          (iso.incidenceIso.cSkeletonEdgeEquiv.symm first).1 := by
      rw [← iso.incidenceIso.mem_cSkeletonEdgeEquiv_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hfirstMem
    have hsecondSource :
        iso.incidenceIso.edgeEquiv.symm secondEdge ∈
          (iso.incidenceIso.cSkeletonEdgeEquiv.symm second).1 := by
      rw [← iso.incidenceIso.mem_cSkeletonEdgeEquiv_iff,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hsecondMem
    have hlineSource :
        source.incidence.lineOfEdge
            (iso.incidenceIso.edgeEquiv.symm firstEdge) =
          source.incidence.lineOfEdge
            (iso.incidenceIso.edgeEquiv.symm secondEdge) := by
      apply iso.incidenceIso.lineEquiv.injective
      rw [← iso.incidenceIso.lineOfEdge_map,
        ← iso.incidenceIso.lineOfEdge_map,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hline
    have hsource := reduction.sameLine_sameParticle
      (iso.incidenceIso.cSkeletonEdgeEquiv.symm first)
      (iso.incidenceIso.cSkeletonEdgeEquiv.symm second)
      ⟨iso.incidenceIso.edgeEquiv.symm firstEdge, hfirstSource,
        iso.incidenceIso.edgeEquiv.symm secondEdge, hsecondSource,
        hlineSource⟩
    show ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
        (reduction.segmentPieceEquiv.trans
          (h.maximalPieceEquiv.trans
            (maximalPieceHorizonCast
              (associatedTransportTime_eq_of_bounds
                iso.bounds_eq tau))))) first).1.particle =
      ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
        (reduction.segmentPieceEquiv.trans
          (h.maximalPieceEquiv.trans
            (maximalPieceHorizonCast
              (associatedTransportTime_eq_of_bounds
                iso.bounds_eq tau))))) second).1.particle
    simp only [Equiv.trans_apply, maximalPieceHorizonCast_particle,
      TrajectoryConjugate.maximalPieceEquiv_particle]
    exact congrArg e hsource
  layer_time := by
    intro atom
    have hsource := reduction.layer_time
      (iso.incidenceIso.atomEquiv.symm atom)
    have hwindow := associatedLayerTimeWindow_eq iso tau
      (iso.incidenceIso.atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at hwindow
    show (reduction.events.eventTime
        (iso.incidenceIso.atomEquiv.symm atom)) ∈ _
    rw [hwindow]
    exact hsource

/-- Sided incidence of a maximal ov-segment transfers along a
raw-incidence isomorphism. -/
theorem RawIncidenceIso.incidentAtOnSide_map {M M' : RawIncidence}
    (iso : RawIncidenceIso M M') {segment : M.MaximalOvSegment}
    {atom : M.Atom} {side : Side}
    (h : segment.IncidentAtOnSide atom side) :
    (iso.cSkeletonEdgeEquiv segment).IncidentAtOnSide
      (iso.atomEquiv atom) side := by
  obtain ⟨edge, hmem, hedge⟩ := h
  exact ⟨iso.edgeEquiv edge,
    (iso.mem_cSkeletonEdgeEquiv_iff _ _).mpr hmem,
    (iso.edgeAtAtomOnSide_iff _ _ _).mpr hedge⟩

/-- The transported event time of a corresponded atom is the source event
time. -/
theorem AssociatedTopologicalReduction.isoTransport_eventTime
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso source target)
    (h : TrajectoryConjugate gamma gamma' e)
    (hwf : target.WellFormed)
    (reduction : AssociatedTopologicalReduction source epsilon gamma tau)
    (atom : source.incidence.Atom) :
    (reduction.isoTransport iso h hwf).events.eventTime
        (iso.incidenceIso.atomEquiv atom) =
      reduction.events.eventTime atom := by
  show reduction.events.eventTime
    (iso.incidenceIso.atomEquiv.symm (iso.incidenceIso.atomEquiv atom)) = _
  rw [Equiv.symm_apply_apply]

/-- The transported segment-piece assignment at a corresponded segment
keeps the source time carrier. -/
theorem AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_times
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso source target)
    (h : TrajectoryConjugate gamma gamma' e)
    (hwf : target.WellFormed)
    (reduction : AssociatedTopologicalReduction source epsilon gamma tau)
    (segment : source.incidence.MaximalOvSegment) :
    (((reduction.isoTransport iso h hwf).segmentPieceEquiv
        (iso.incidenceIso.cSkeletonEdgeEquiv segment)).1).times =
      ((reduction.segmentPieceEquiv segment).1).times := by
  show (((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
      (reduction.segmentPieceEquiv.trans
        (h.maximalPieceEquiv.trans
          (maximalPieceHorizonCast
            (associatedTransportTime_eq_of_bounds iso.bounds_eq tau)))))
      (iso.incidenceIso.cSkeletonEdgeEquiv segment)).1).times = _
  simp only [Equiv.trans_apply, maximalPieceHorizonCast_times,
    TrajectoryConjugate.maximalPieceEquiv_times,
    Equiv.symm_apply_apply]

/-- The transported segment-piece assignment at a corresponded segment
carries the source particle through the index equivalence. -/
theorem AssociatedTopologicalReduction.isoTransport_segmentPieceEquiv_particle
    {d n n' : ℕ} {source target : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d n} {gamma' : RawTrajectory d n'}
    {e : Fin n ≃ Fin n'} {tau : ℝ≥0}
    (iso : MoleculeDataIso source target)
    (h : TrajectoryConjugate gamma gamma' e)
    (hwf : target.WellFormed)
    (reduction : AssociatedTopologicalReduction source epsilon gamma tau)
    (segment : source.incidence.MaximalOvSegment) :
    ((reduction.isoTransport iso h hwf).segmentPieceEquiv
        (iso.incidenceIso.cSkeletonEdgeEquiv segment)).1.particle =
      e ((reduction.segmentPieceEquiv segment).1.particle) := by
  show ((iso.incidenceIso.cSkeletonEdgeEquiv.symm.trans
      (reduction.segmentPieceEquiv.trans
        (h.maximalPieceEquiv.trans
          (maximalPieceHorizonCast
            (associatedTransportTime_eq_of_bounds iso.bounds_eq tau)))))
      (iso.incidenceIso.cSkeletonEdgeEquiv segment)).1.particle = _
  simp only [Equiv.trans_apply, maximalPieceHorizonCast_particle,
    TrajectoryConjugate.maximalPieceEquiv_particle,
    Equiv.symm_apply_apply]

end

end Boltzmann.Molecule
