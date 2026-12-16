module

public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery

/-!
# Exact actual piece carriers in the original closed window

The existing global piece-to-cell inclusion and the original temporal
partition imply the converse inside the reduction horizon: use coverage
by the actual maximal pieces at the same physical particle, then uniqueness
of the original segment cell. No extension past the horizon is asserted.
The finite original time inequalities also give joint measurability.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Inside the original closed window, an actual represented piece has
exactly its original segment time cell. All C/O kinds and endpoints remain. -/
theorem AssociatedTopologicalReduction.mem_segmentPiece_iff_originalTimeCell
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) (query : ℝ≥0)
    (bounded : query ≤ associatedTransportTime data tau) :
    query ∈ (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times ↔
      query ∈ definition73OvSegmentTimeCell (fun atom => (r.events.eventTime atom : ℝ))
        (data.incidence.maximalOvSegmentOf edge) := by
  constructor
  · exact r.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece _ query
  · intro cell
    let times : Definition73RealAtomTimes data.incidence := fun atom => (r.events.eventTime atom : ℝ)
    have order : ∀ parent child, data.incidence.Parent parent child → times child < times parent := by
      intro parent child relation
      exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
    obtain ⟨piece, properties, _uniquePiece⟩ := existsUnique_maximalTrajectoryLinearPiece_through_time
      gamma (associatedTransportTime data tau) (r.lineParticleEquiv (data.incidence.lineOfEdge edge)) query bounded
    obtain ⟨segment, represented⟩ := r.segmentPieceEquiv.surjective piece
    have member : query ∈ (r.segmentPieceEquiv segment).1.times := represented.symm ▸ properties.2
    have segmentCell := r.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece segment query member
    have segmentOwner : ∀ other ∈ segment.1, data.incidence.lineOfEdge other = data.incidence.lineOfEdge edge := by
      intro other inside
      have canonical := data.incidence.eq_maximalOvSegmentOf_of_mem segment inside
      apply r.lineParticle_injective
      have owner := (r.segmentPiece_particle_eq_lineParticle other).symm
      rw [← canonical, represented] at owner
      exact owner.trans properties.1
    have originalOwner : ∀ other ∈ (data.incidence.maximalOvSegmentOf edge).1,
        data.incidence.lineOfEdge other = data.incidence.lineOfEdge edge := by
      intro other inside
      exact data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
        (data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment _ inside
          (data.incidence.mem_maximalOvSegmentOf edge))
    obtain ⟨_chosen, _present, only⟩ :=
      r.moleculeWellFormed.linePathWellFormed.existsUnique_segment_mem_definition73OvSegmentTimeCell
        times order (data.incidence.lineOfEdge edge) query
    have same : segment = data.incidence.maximalOvSegmentOf edge :=
      (only segment ⟨segmentOwner, segmentCell⟩).trans
        (only _ ⟨originalOwner, cell⟩).symm
    rwa [← same]

/-- Literal original piece-cell tests of measurable atom times and a
measurable query are measurable, including strict lower and closed upper ends. -/
theorem measurableSet_originalOvSegmentTimeCell
    {X : Type*} [MeasurableSpace X] {M : RawIncidence}
    (times : X → Definition73RealAtomTimes M) (query : X → ℝ≥0)
    (timesMeasurable : Measurable times) (queryMeasurable : Measurable query)
    (segment : M.MaximalOvSegment) :
    MeasurableSet {point | query point ∈ definition73OvSegmentTimeCell (times point) segment} := by
  change MeasurableSet {point | ∃ edge ∈ segment.1,
    (∀ atom, M.EdgeAtAtomOnSide atom .top edge → times point atom < (query point : ℝ)) ∧
    (∀ atom, M.EdgeAtAtomOnSide atom .bottom edge → (query point : ℝ) ≤ times point atom)}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro edge
  by_cases member : edge ∈ segment.1
  · simp only [member, true_and, Set.ofPred_and, Set.ofPred_forall]
    apply MeasurableSet.inter
    · apply MeasurableSet.iInter
      intro atom
      apply MeasurableSet.iInter
      intro _incidence
      exact measurableSet_lt ((measurable_pi_apply atom).comp timesMeasurable) queryMeasurable.coe_nnreal_real
    · apply MeasurableSet.iInter
      intro atom
      apply MeasurableSet.iInter
      intro _incidence
      exact measurableSet_le queryMeasurable.coe_nnreal_real ((measurable_pi_apply atom).comp timesMeasurable)
  · simp only [member, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

end
end Boltzmann.Molecule
