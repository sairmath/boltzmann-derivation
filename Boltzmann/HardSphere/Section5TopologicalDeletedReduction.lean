module

public import Boltzmann.HardSphere.Section5TopologicalClusterGeometry
public import Boltzmann.Molecule.TrajectoryPieceCollisionSideBounds
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# The actual supported cluster product reduces to its genuine all-O C target

The original cluster witnesses construct the product's complete maximal
pieces and C-event correspondence. The supplied genuine all-O deletion
transports precisely those original segments and C-atoms. Its C target has
no O-event obligation. Thus the actual first cluster factor already supplies
the reduction needed for the prescribed flow; this does not identify it
with the complete three-factor paper weight.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem skeleton_map {source target : MoleculeData}
    (deletion : AllODeletion source target) (edge : source.incidence.Edge) :
    deletion.cSkeletonEdgeEquiv (source.incidence.maximalOvSegmentOf edge) =
      target.incidence.maximalOvSegmentOf (definition57AllODeletionEdgeMap deletion edge) := by
  induction deletion with
  | done => rfl
  | step first rest ih =>
      change rest.cSkeletonEdgeEquiv (first.cSkeletonEdgeEquiv _) = _
      rw [first.cSkeletonEdgeEquiv_maximalOvSegmentOf]
      exact ih _

private theorem line_map {source target : MoleculeData}
    (deletion : AllODeletion source target) (edge : source.incidence.Edge) :
    target.incidence.lineOfEdge (definition57AllODeletionEdgeMap deletion edge) =
      deletion.lineEquiv (source.incidence.lineOfEdge edge) := by
  induction deletion with
  | done => rfl
  | step first rest ih =>
      exact (ih (first.edgeMap edge)).trans
        (congrArg rest.lineEquiv (first.lineOfEdge_map edge))

private theorem edge_surjective {source target : MoleculeData}
    (deletion : AllODeletion source target) : Function.Surjective (definition57AllODeletionEdgeMap deletion) := by
  induction deletion with
  | done => exact Function.surjective_id
  | step first rest ih => exact ih.comp first.edgeMap_surjective

private theorem cast_piece_particle {d n : ℕ} {gamma : RawTrajectory d n}
    {a b : ℝ≥0} (same : a = b) (piece : MaximalTrajectoryLinearPiece gamma a) :
    (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) same) piece).1.particle = piece.1.particle := by
  subst b
  rfl

private theorem cast_piece_touch {d n : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d n}
    {a b : ℝ≥0} (same : a = b) (piece : MaximalTrajectoryLinearPiece gamma a)
    (event : CollisionOccurrenceOn epsilon gamma a) (side : Side)
    (touch : piece.1.TouchesCollisionOnSide side event) :
    (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) same) piece).1.TouchesCollisionOnSide side
      (Equiv.cast (congrArg (CollisionOccurrenceOn epsilon gamma) same) event) := by
  subst b
  exact touch

private theorem parent_order {d n : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d n} (onlyC : data.IsCMolecule)
    (pieces : data.incidence.MaximalOvSegment ≃ MaximalTrajectoryLinearPiece gamma (associatedTransportTime data tau))
    (events : AssociatedAtomEventCorrespondence data epsilon gamma tau)
    (admissible : AdmissibleTrajectoryOn epsilon gamma (associatedReductionTimeWindow data tau))
    (incidence : ∀ (atom : data.incidence.CollisionAtom) (segment : data.incidence.MaximalOvSegment) (side : Side),
      segment.IncidentAtOnSide atom.1 side → (pieces segment).1.TouchesCollisionOnSide side (events.collisionEquiv atom)) :
    ∀ {parent child : data.incidence.Atom}, data.incidence.Parent parent child →
      events.eventTime child < events.eventTime parent := by
  intro parent child relation
  obtain ⟨edge, _, parentIncidence, childIncidence⟩ := relation
  let segment := data.incidence.maximalOvSegmentOf edge
  let parentC : data.incidence.CollisionAtom := ⟨parent, onlyC parent⟩
  let childC : data.incidence.CollisionAtom := ⟨child, onlyC child⟩
  have parentTouch := incidence parentC segment .bottom
    ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, parentIncidence⟩
  have childTouch := incidence childC segment .top
    ⟨edge, data.incidence.mem_maximalOvSegmentOf edge, childIncidence⟩
  obtain ⟨query, member⟩ := (pieces segment).1.nonempty
  have lower := (pieces segment).1.collisionTime_lt_of_touchesCollisionOnSide_top
    admissible (events.collisionEquiv childC) childTouch query member
  have upper := (pieces segment).1.le_collisionTime_of_touchesCollisionOnSide_bottom
    (events.collisionEquiv parentC) parentTouch query member
  rw [events.collision_time childC, events.collision_time parentC]
  exact lower.trans_le upper

/-- One physical-input AE set precedes all original cluster witnesses.
Their actual product has a fully constructed reduction to the genuine C
target, with its exact transported original particle-line chart. -/
theorem ae_canonicalClusterProduct_deletedReduction
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (labelBounds : ∀ line : M.molecule.data.incidence.Line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (labelInjective : Function.Injective M.molecule.labels)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted labelBounds labelInjective
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ _witnesses : (cluster : Definition57ExactCluster M.molecule) →
          ActualMoleculeWitness hd positive Lambda Gamma tau.1 (boundary.clusters.molecule cluster) initial,
        ∃ reduction : AssociatedTopologicalReduction deleted.target epsilon
            (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial) tau.1,
          ∀ line : deleted.target.incidence.Line,
            reduction.lineParticle line = Identity.equivFin (deleted.deletion.lineEquiv.symm line) := by
  let boundary := definition57ExactCanonicalCarrierBoundary_of_labels M deleted labelBounds labelInjective
  have horizon : associatedTransportTime M.molecule.data tau.1 = associatedTransportTime deleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1
  filter_upwards [ae_physicalClusterProduct_admissible M boundary hd positive Lambda Gamma tau.1,
    ae_canonicalClusterProduct_collisionEquiv_incidence M deleted labelBounds labelInjective
      hd positive Lambda Gamma tau.1] with initial admissible correspondence
  intro witnesses
  let gamma := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
  let originalPieces := physicalClusterProductSegmentPieceEquiv M boundary hd positive Lambda Gamma initial witnesses
  let pieces : deleted.target.incidence.MaximalOvSegment ≃
      MaximalTrajectoryLinearPiece gamma (associatedTransportTime deleted.target tau.1) :=
    deleted.deletion.cSkeletonEdgeEquiv.symm.trans
      (originalPieces.trans (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) horizon)))
  obtain ⟨originalCollisions, _clocks, originalIncidence⟩ := correspondence witnesses
  let collisions : deleted.target.incidence.CollisionAtom ≃
      CollisionOccurrenceOn epsilon gamma (associatedTransportTime deleted.target tau.1) :=
    deleted.deletion.cAtomEquiv.symm.trans
      (originalCollisions.trans (Equiv.cast (congrArg (CollisionOccurrenceOn epsilon gamma) horizon)))
  have noO (atom : deleted.target.incidence.OverlapAtom) : False := by
    have kind := deleted.isCMolecule atom.1
    rw [atom.2] at kind
    contradiction
  let events : AssociatedAtomEventCorrespondence deleted.target epsilon gamma tau.1 :=
    { eventTime := fun atom => (collisions ⟨atom, deleted.isCMolecule atom⟩).time
      collisionEquiv := collisions
      overlapEmbedding := ⟨fun atom => (noO atom).elim, fun atom => (noO atom).elim⟩
      collision_time := fun _ => rfl
      overlap_time := fun atom => (noO atom).elim }
  have targetAdmissible : AdmissibleTrajectoryOn epsilon gamma
      (associatedReductionTimeWindow deleted.target tau.1) := by
    simpa only [associatedReductionTimeWindow, horizon] using admissible witnesses
  have incident (atom : deleted.target.incidence.CollisionAtom)
      (segment : deleted.target.incidence.MaximalOvSegment) (side : Side)
      (member : segment.IncidentAtOnSide atom.1 side) :
      (pieces segment).1.TouchesCollisionOnSide side (events.collisionEquiv atom) := by
    let sourceAtom := deleted.deletion.cAtomEquiv.symm atom
    let sourceSegment := deleted.deletion.cSkeletonEdgeEquiv.symm segment
    have sourceMember : sourceSegment.IncidentAtOnSide sourceAtom.1 side := by
      apply (deleted.deletion.cSkeletonEdgeIncidentAtOnSide_map_iff sourceSegment sourceAtom side).mp
      simpa only [sourceAtom, sourceSegment, Equiv.apply_symm_apply,
        RawIncidence.MaximalOvSegment.IncidentAtOnSide,
        RawIncidence.CSkeletonEdgeIncidentAtOnSide] using member
    exact cast_piece_touch horizon (originalPieces sourceSegment)
      (originalCollisions sourceAtom) side (originalIncidence sourceAtom sourceSegment side sourceMember)
  have particles (edge : deleted.target.incidence.Edge) :
      (pieces (deleted.target.incidence.maximalOvSegmentOf edge)).1.particle =
        Identity.equivFin (deleted.deletion.lineEquiv.symm (deleted.target.incidence.lineOfEdge edge)) := by
    obtain ⟨sourceEdge, rfl⟩ := edge_surjective deleted.deletion edge
    change (Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) horizon)
      (originalPieces (deleted.deletion.cSkeletonEdgeEquiv.symm _))).1.particle = _
    rw [cast_piece_particle horizon, ← skeleton_map, Equiv.symm_apply_apply]
    rw [physicalClusterProductSegmentPieceEquiv_particle, line_map, Equiv.symm_apply_apply]
  have targetLowest : deleted.target.layers.bounds.ellLo = ell := by
    rw [← deleted.deletion.bounds_eq]
    exact M.lowestLayer_eq
  have targetHighest : deleted.target.layers.bounds.ellHi = ell := by
    rw [← deleted.deletion.bounds_eq]
    exact M.highestLayer_eq
  let reduction : AssociatedTopologicalReduction deleted.target epsilon gamma tau.1 :=
    { dimension_at_least_two := hd
      lowestLayerPositive := by rw [targetLowest]; exact M.layer_positive
      epsilon_pos := positive
      tau_pos := tau.2
      moleculeWellFormed := deleted.wellFormed
      trajectoryAdmissible := targetAdmissible
      segmentPieceEquiv := pieces
      events := events
      collision_incidence := incident
      overlap_incidence := fun atom => (noO atom).elim
      parent_time_order := parent_order deleted.isCMolecule pieces events targetAdmissible incident
      sameLine_sameParticle := by
        intro first second related
        obtain ⟨firstEdge, firstMember, secondEdge, secondMember, sameLine⟩ := related
        have firstRead := particles firstEdge
        have secondRead := particles secondEdge
        rw [← deleted.target.incidence.eq_maximalOvSegmentOf_of_mem first firstMember] at firstRead
        rw [← deleted.target.incidence.eq_maximalOvSegmentOf_of_mem second secondMember] at secondRead
        exact firstRead.trans ((congrArg (fun line => Identity.equivFin (deleted.deletion.lineEquiv.symm line))
          sameLine).trans secondRead.symm)
      layer_time := by
        intro atom
        have atomLayer : (deleted.target.layers.atomLayer atom).1 = ell := by
          have lower := AtomLayer.lower_le (deleted.target.layers.atomLayer atom)
          have upper := AtomLayer.le_upper (deleted.target.layers.atomLayer atom)
          omega
        simp only [associatedLayerTimeWindow, atomLayer, targetLowest, Nat.sub_self,
          Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
        have actual := (events.collisionEquiv ⟨atom, deleted.isCMolecule atom⟩).time_mem_window
        have horizonTarget : associatedTransportTime deleted.target tau.1 = tau.1 := by
          simp only [associatedTransportTime, associatedLayerCount, targetLowest, targetHighest,
            Nat.sub_self, zero_add, Nat.cast_one, one_mul]
        simpa only [horizonTarget] using actual }
  refine ⟨reduction, ?_⟩
  intro line
  change (pieces (deleted.target.incidence.maximalOvSegmentOf
    (deleted.wellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle = _
  rw [particles, deleted.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
