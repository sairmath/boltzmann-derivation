module

public import Boltzmann.HardSphere.AssociatedReductionIsoAssembly
public import Boltzmann.Molecule.ODeletionCSkeleton
public import Boltzmann.Molecule.Definition73ODeletionParentOrder

/-!
# The same physical trajectory after the error O is deleted

Section 14.3 Point 5 reduces a positive-source-rho error molecule to its
supplied exact T source. One O-deletion preserves maximal free-flight
segments and all collisions; its overlap events restrict to retained
O-atoms. The actual source reduction therefore gives a complete reduction
of the supplied target on the SAME trajectory and time window.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion
open Classical HardSphere
open scoped NNReal
noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

private theorem segment_preimage (segment : target.incidence.MaximalOvSegment)
    {old : source.incidence.Edge} (member : deletion.edgeMap old ∈ segment.val) :
    old ∈ (deletion.cSkeletonEdgeEquiv.symm segment).val := by
  have owner : deletion.cSkeletonEdgeEquiv (source.incidence.maximalOvSegmentOf old) = segment :=
    (deletion.cSkeletonEdgeEquiv_maximalOvSegmentOf old).trans
      (target.incidence.eq_maximalOvSegmentOf_of_mem segment member).symm
  rw [← owner, Equiv.symm_apply_apply]
  exact source.incidence.mem_maximalOvSegmentOf old

private theorem segment_incidence (segment : target.incidence.MaximalOvSegment)
    (atom : target.incidence.Atom) (side : Side)
    (incident : segment.IncidentAtOnSide atom side) :
    (deletion.cSkeletonEdgeEquiv.symm segment).IncidentAtOnSide
      (deletion.atomEquiv.symm atom).val side := by
  obtain ⟨edge, member, incidence⟩ := incident
  obtain ⟨old, original, image⟩ := deletion.exists_edgeAtAtomOnSide_of_target atom side edge incidence
  exact ⟨old, segment_preimage deletion segment (image.symm ▸ member), original⟩

private def overlapReader : target.incidence.OverlapAtom ↪ source.incidence.OverlapAtom where
  toFun atom := ⟨(deletion.atomEquiv.symm atom.val).val, by
    have kind := deletion.atomKind_map (deletion.atomEquiv.symm atom.val)
    rw [Equiv.apply_symm_apply] at kind
    exact kind.symm.trans atom.property⟩
  inj' := by
    intro first second equal
    apply Subtype.ext
    apply deletion.atomEquiv.symm.injective
    exact Subtype.ext (congrArg (fun atom : source.incidence.OverlapAtom => atom.val) equal)

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (r : AssociatedTopologicalReduction source epsilon gamma tau)

private def events : AssociatedAtomEventCorrespondence target epsilon gamma tau where
  eventTime atom := r.events.eventTime (deletion.atomEquiv.symm atom).val
  collisionEquiv := deletion.cAtomEquiv.symm.trans
    (r.events.collisionEquiv.trans
      (collisionOccurrenceHorizonCast (associatedTransportTime_eq_of_bounds deletion.bounds_eq tau)))
  overlapEmbedding := (overlapReader deletion).trans
    (r.events.overlapEmbedding.trans
      (overlapOccurrenceHorizonCast (associatedTransportTime_eq_of_bounds deletion.bounds_eq tau)).toEmbedding)
  collision_time atom := r.events.collision_time (deletion.cAtomEquiv.symm atom)
  overlap_time atom := r.events.overlap_time (overlapReader deletion atom)

private theorem collision_touch_cast {T T' : ℝ≥0} (h : T = T')
    (piece : MaximalTrajectoryLinearPiece gamma T)
    (event : CollisionOccurrenceOn epsilon gamma T) (side : Side) :
    ((maximalPieceHorizonCast h) piece).val.TouchesCollisionOnSide side
      ((collisionOccurrenceHorizonCast h) event) ↔ piece.val.TouchesCollisionOnSide side event := by
  subst h
  rfl

private theorem overlap_touch_cast {T T' : ℝ≥0} (h : T = T')
    (piece : MaximalTrajectoryLinearPiece gamma T)
    (event : OverlapOccurrenceOn epsilon gamma T) (side : Side) :
    ((maximalPieceHorizonCast h) piece).val.TouchesOverlapOnSide side
      ((overlapOccurrenceHorizonCast h) event) ↔ piece.val.TouchesOverlapOnSide side event := by
  subst h
  rfl

/-- Delete the supplied error O without changing the physical trajectory,
particle identities, retained event times or layer horizon. -/
def section14Reduction : AssociatedTopologicalReduction target epsilon gamma tau where
  dimension_at_least_two := r.dimension_at_least_two
  lowestLayerPositive := by rw [← deletion.bounds_eq]; exact r.lowestLayerPositive
  epsilon_pos := r.epsilon_pos
  tau_pos := r.tau_pos
  moleculeWellFormed := deletion.targetWellFormed
  trajectoryAdmissible := by
    unfold associatedReductionTimeWindow
    rw [← associatedTransportTime_eq_of_bounds deletion.bounds_eq tau]
    exact r.trajectoryAdmissible
  segmentPieceEquiv := deletion.cSkeletonEdgeEquiv.symm.trans
    (r.segmentPieceEquiv.trans
      (maximalPieceHorizonCast (associatedTransportTime_eq_of_bounds deletion.bounds_eq tau)))
  events := events deletion r
  collision_incidence := by
    intro atom segment side incident
    exact (collision_touch_cast (associatedTransportTime_eq_of_bounds deletion.bounds_eq tau)
      (r.segmentPieceEquiv (deletion.cSkeletonEdgeEquiv.symm segment))
      (r.events.collisionEquiv (deletion.cAtomEquiv.symm atom)) side).mpr
      (r.collision_incidence (deletion.cAtomEquiv.symm atom) _ side
        (segment_incidence deletion segment atom.val side incident))
  overlap_incidence := by
    intro atom segment side incident
    exact (overlap_touch_cast (associatedTransportTime_eq_of_bounds deletion.bounds_eq tau)
      (r.segmentPieceEquiv (deletion.cSkeletonEdgeEquiv.symm segment))
      (r.events.overlapEmbedding (overlapReader deletion atom)) side).mpr
      (r.overlap_incidence (overlapReader deletion atom) _ side
        (segment_incidence deletion segment atom.val side incident))
  parent_time_order := by
    intro parent child related
    have path := deletion.parent_transGen_source related
    have ordered : ∀ {upper lower : source.incidence.Atom},
        Relation.TransGen source.incidence.Parent upper lower →
          r.events.eventTime lower < r.events.eventTime upper := by
      intro upper lower chain
      induction chain using Relation.TransGen.trans_induction_on with
      | single step => exact r.parent_time_order step
      | trans _ _ first second => exact lt_trans second first
    exact ordered path
  sameLine_sameParticle := by
    rintro first second ⟨firstEdge, firstMember, secondEdge, secondMember, sameLine⟩
    obtain ⟨oldFirst, imageFirst⟩ := deletion.edgeMap_surjective firstEdge
    obtain ⟨oldSecond, imageSecond⟩ := deletion.edgeMap_surjective secondEdge
    have lines : source.incidence.lineOfEdge oldFirst = source.incidence.lineOfEdge oldSecond := by
      apply deletion.lineEquiv.injective
      rw [← deletion.lineOfEdge_map, ← deletion.lineOfEdge_map, imageFirst, imageSecond]
      exact sameLine
    have particles := r.sameLine_sameParticle (deletion.cSkeletonEdgeEquiv.symm first)
      (deletion.cSkeletonEdgeEquiv.symm second)
      ⟨oldFirst, segment_preimage deletion first (imageFirst.symm ▸ firstMember),
        oldSecond, segment_preimage deletion second (imageSecond.symm ▸ secondMember), lines⟩
    simpa only [Equiv.trans_apply, maximalPieceHorizonCast_particle] using particles
  layer_time := by
    intro atom
    have layer := deletion.atomLayer_map (deletion.atomEquiv.symm atom)
    rw [Equiv.apply_symm_apply] at layer
    have window : associatedLayerTimeWindow target tau (target.layers.atomLayer atom) =
        associatedLayerTimeWindow source tau
          (source.layers.atomLayer (deletion.atomEquiv.symm atom).val) := by
      unfold associatedLayerTimeWindow
      rw [layer]
      simp only [AtomLayer.val_cast]
      rw [← deletion.bounds_eq]
    rw [window]
    exact r.layer_time _

end
end Boltzmann.Molecule.ODeletion
