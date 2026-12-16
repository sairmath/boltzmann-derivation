module

public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Mathlib.Topology.Order.T5
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Original C-reduction pieces have neighborhoods away from atom clocks

The actual piece-to-cell theorem gives the original edge inequalities.
Avoidance of atom clocks makes them strict. Inside the ORIGINAL local
window, actual trajectory recovery and the original edge-cell reader give
free transport on this open interval. Global maximality absorbs that same
interval into the original represented piece, supplying both side germs.
No extension of trajectory equality beyond the original window is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Filter Topology Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- A neighborhood in a genuine piece gives both original temporal
approaches, with the source's membership convention at time zero. -/
theorem TrajectoryLinearPiece.approaches_of_times_mem_nhds
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (time : ℝ≥0)
    (neighborhood : piece.times ∈ 𝓝 time) :
    piece.ApproachesTimeFromSide .bottom time ∧
      piece.ApproachesTimeFromSide .top time := by
  have closureAt (sideTimes : Set ℝ≥0) (side : time ∈ closure sideTimes) :
      time ∈ closure (piece.times ∩ sideTimes) := by
    rw [mem_closure_iff_nhdsWithin_neBot,
      nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds neighborhood)]
    exact mem_closure_iff_nhdsWithin_neBot.mp side
  constructor
  · by_cases atZero : time = 0
    · exact Or.inr ⟨atZero, mem_of_mem_nhds neighborhood⟩
    · apply Or.inl
      apply closureAt
      rw [closure_Iio' (show (Iio time).Nonempty from
        ⟨0, Set.mem_Iio.mpr (lt_of_le_of_ne zero_le (Ne.symm atZero))⟩)]
      exact Set.mem_Iic.mpr le_rfl
  · apply closureAt
    rw [closure_Ioi]
    exact Set.mem_Ici.mpr le_rfl

/-- At an interior query avoiding its actual C-atom clocks, an actual
C-reduction's original complete represented piece contains a neighborhood.
Membership and regular motion are derived from the actual reduction. -/
theorem AssociatedTopologicalReduction.segmentPiece_times_mem_nhds_of_isCMolecule
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {tau : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (isC : data.IsCMolecule) (edge : data.incidence.Edge) (query : ℝ≥0)
    (interior : query ∈ Ioo 0 (associatedTransportTime data tau))
    (noAtom : ∀ atom : data.incidence.Atom, query ≠ r.events.eventTime atom)
    (member : query ∈ (r.segmentPieceEquiv
      (data.incidence.maximalOvSegmentOf edge)).1.times) :
    (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.times ∈ 𝓝 query := by
  let piece := r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)
  let times : Definition73RealAtomTimes data.incidence :=
    fun atom => (r.events.eventTime atom : ℝ)
  have order : ∀ parent child, data.incidence.Parent parent child → times child < times parent := by
    intro parent child relation
    exact NNReal.coe_lt_coe.mpr (r.parent_time_order relation)
  obtain ⟨selected, selectedMember, queryCell⟩ :=
    r.mem_definition73OvSegmentTimeCell_of_mem_segmentPiece
      (data.incidence.maximalOvSegmentOf edge) query member
  have selectedEq : selected = edge := by
    apply (isC.sameMaximalOvSegment_iff_eq selected edge).mp
    exact data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      (data.incidence.maximalOvSegmentOf edge) selectedMember
      (data.incidence.mem_maximalOvSegmentOf edge)
  subst selected
  let strictCell : Set ℝ≥0 := {near |
    (∀ atom, data.incidence.EdgeAtAtomOnSide atom .top edge → r.events.eventTime atom < near) ∧
    (∀ atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge → near < r.events.eventTime atom)}
  have strictMember : query ∈ strictCell := by
    constructor
    · intro atom incidence
      exact NNReal.coe_lt_coe.mp (queryCell.1 atom incidence)
    · intro atom incidence
      exact lt_of_le_of_ne (NNReal.coe_le_coe.mp (queryCell.2 atom incidence)) (noAtom atom)
  have strictOpen : IsOpen strictCell := by
    dsimp only [strictCell]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun atom =>
      isOpen_iInter_of_finite fun _ => ?_).inter ?_
    · exact isOpen_lt continuous_const continuous_id
    · refine isOpen_iInter_of_finite fun atom => isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt continuous_id continuous_const
  have strictConnected : strictCell.OrdConnected := by
    constructor
    intro first firstMember last lastMember near between
    exact ⟨fun atom incidence => (firstMember.1 atom incidence).trans_le between.1,
      fun atom incidence => between.2.trans_lt (lastMember.2 atom incidence)⟩
  let neighborhood := strictCell ∩ Ioo 0 (associatedTransportTime data tau)
  have neighborhoodMember : query ∈ neighborhood := ⟨strictMember, interior⟩
  have neighborhoodNhds : neighborhood ∈ 𝓝 query :=
    (strictOpen.inter isOpen_Ioo).mem_nhds neighborhoodMember
  have flight : ParticleFreeFlightOn gamma piece.1.particle neighborhood := by
    apply particleFreeFlightOn_iff_exists_freeTransport.mpr
    refine ⟨r.localClockEdgePhase edge, ?_⟩
    intro near nearby
    have cell : near ∈ definition73EdgeTimeCell times edge :=
      ⟨fun atom incidence => NNReal.coe_lt_coe.mpr (nearby.1.1 atom incidence),
        fun atom incidence => NNReal.coe_le_coe.mpr (nearby.1.2 atom incidence).le⟩
    have recovered := r.eqOn_definition73AssembledTrajectory_localClock
      ⟨nearby.2.1.le, nearby.2.2.le⟩
    change gamma near (r.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle = _
    rw [r.segmentPiece_particle_eq_lineParticle edge, recovered]
    exact r.moleculeWellFormed.linePathWellFormed.definition73AssembledTrajectory_of_mem_edgeTimeCell
      r.lineParticleEquiv r.localClockEdgePhase times order edge near cell
  let extended : TrajectoryLinearPiece gamma (associatedTransportTime data tau) :=
    { particle := piece.1.particle
      times := piece.1.times ∪ neighborhood
      nonempty := piece.1.nonempty.mono Set.subset_union_left
      ordConnected := ordConnected_union_of_mem piece.1.ordConnected
        (strictConnected.inter inferInstance) member neighborhoodMember
      closureMeetsHorizon := piece.1.closureMeetsHorizon.mono
        (Set.inter_subset_inter_left _ (closure_mono Set.subset_union_left))
      freeFlight := particleFreeFlightOn_union piece.1.freeFlight flight member neighborhoodMember }
  have absorbed : neighborhood ⊆ piece.1.times :=
    Set.subset_union_right.trans
      ((piece.1.isMaximal_iff.mp piece.2) extended ⟨rfl, Set.subset_union_left⟩)
  exact Filter.mem_of_superset neighborhoodNhds absorbed

end

end Boltzmann.Molecule
