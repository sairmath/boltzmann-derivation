module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryReaders
public import Boltzmann.Molecule.Definition73AllEdgePhaseAttachment
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Actual outgoing trajectory readers satisfy the C serial rule

A top incidence approaches the actual event through strictly later times.
The joint physical outgoing phase limit therefore identifies the affine
reader of that original top segment, including a terminal outgoing germ.
The event's left-continuous incoming velocity is never used as its outgoing
value. For a supplied C-molecule associated reduction, the original four-port
presentation consequently satisfies the literal Definition 7.3 serial output.
These are forward representation results; no trajectory existence, physical
support nonemptiness, or quantitative goodness bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Filter
open scoped NNReal

noncomputable section

namespace TrajectoryLinearPiece

/-- The affine phase of an actual top-side piece agrees at the event with
its supplied physical right limit. This uses the top carrier itself and
also applies to an outgoing germ beyond the represented closed horizon. -/
theorem toy_freeTransport_eq_of_outgoing_limit
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon time : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon)
    (htop : piece.ApproachesTimeFromSide .top time)
    {outgoing : PhasePoint d}
    (hlimit : Tendsto (fun t => gamma t piece.particle)
      (nhdsWithin time (Set.Ioi time)) (nhds outgoing)) :
    Kinetic.freeTransport (time : ℝ) piece.toyVirtualPhase = outgoing := by
  haveI : NeBot (nhdsWithin time (piece.times ∩ Set.Ioi time)) :=
    mem_closure_iff_nhdsWithin_neBot.mp htop
  have hactual := hlimit.mono_left
    (nhdsWithin_mono time (show piece.times ∩ Set.Ioi time ⊆ Set.Ioi time from
      Set.inter_subset_right))
  have hcontinuous : Continuous (fun t : ℝ≥0 =>
      Kinetic.freeTransport (t : ℝ) piece.toyVirtualPhase) := by
    unfold Kinetic.freeTransport
    fun_prop
  have haffine := hcontinuous.continuousAt.tendsto.mono_left
    (show nhdsWithin time (piece.times ∩ Set.Ioi time) ≤ nhds time from
      nhdsWithin_le_nhds)
  have heq : (fun t => gamma t piece.particle) =ᶠ[
      nhdsWithin time (piece.times ∩ Set.Ioi time)]
      (fun t => Kinetic.freeTransport (t : ℝ) piece.toyVirtualPhase) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact piece.toy_phase_eq_freeTransport ht.1
  exact tendsto_nhds_unique (haffine.congr' heq.symm) hactual

end TrajectoryLinearPiece

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}

private theorem toy_presented_edge_incident
    (atom : data.incidence.Atom) (side : Side) (port : data.incidence.Port)
    (hatom : data.incidence.portAtom port = atom)
    (hside : data.incidence.portSide port = side) :
    (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port)).IncidentAtOnSide
      atom side :=
  ⟨data.incidence.portEdge port, data.incidence.mem_maximalOvSegmentOf _,
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hatom, hside, rfl⟩⟩

/-- Every original branch presentation of an actual C-molecule reduction
obeys the printed C serial output on the trajectory's own edge-phase and
atom-time readers. The proof retains the physical outgoing right limit and
the original serial particle ownership, with no reader-support assumption. -/
theorem toy_serialOutput_of_actual_C_reduction
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule)
    (atom : data.incidence.Atom)
    (presentation : data.incidence.Definition73AtomBranchPresentation atom) :
    presentation.outgoingPhasePair reduction.toyEdgePhase =
      definition73SerialOutput .C epsilon
        (reduction.toyAtomTime atom,
          presentation.incomingPhasePair reduction.toyEdgePhase) := by
  let M := data.incidence
  let event : M.CollisionAtom := ⟨atom, hC atom⟩
  let lowerFirst := M.maximalOvSegmentOf (M.portEdge presentation.bottomFirst)
  let lowerSecond := M.maximalOvSegmentOf (M.portEdge presentation.bottomSecond)
  let upperFirst := M.maximalOvSegmentOf (M.portEdge presentation.topFirst)
  let upperSecond := M.maximalOvSegmentOf (M.portEdge presentation.topSecond)
  have hb₁ := (M.mem_bottomPortsAt atom presentation.bottomFirst).mp
    presentation.bottomFirst_mem
  have hb₂ := (M.mem_bottomPortsAt atom presentation.bottomSecond).mp
    presentation.bottomSecond_mem
  have ht₁ := (M.mem_topPortsAt atom presentation.topFirst).mp presentation.topFirst_mem
  have ht₂ := (M.mem_topPortsAt atom presentation.topSecond).mp presentation.topSecond_mem
  have hbl₁ : lowerFirst.IncidentAtOnSide atom .bottom :=
    toy_presented_edge_incident atom .bottom _ hb₁.1 hb₁.2
  have hbl₂ : lowerSecond.IncidentAtOnSide atom .bottom :=
    toy_presented_edge_incident atom .bottom _ hb₂.1 hb₂.2
  have hul₁ : upperFirst.IncidentAtOnSide atom .top :=
    toy_presented_edge_incident atom .top _ ht₁.1 ht₁.2
  have hul₂ : upperSecond.IncidentAtOnSide atom .top :=
    toy_presented_edge_incident atom .top _ ht₂.1 ht₂.2
  have hlower : lowerFirst ≠ lowerSecond := by
    intro heq
    have hedge : M.portEdge presentation.bottomFirst = M.portEdge presentation.bottomSecond :=
      hC.cSkeletonEdgeEquivEdge.symm.injective heq
    exact presentation.bottomFirst_ne_second
      (reduction.moleculeWellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        hedge hb₁.2 hb₂.2)
  obtain ⟨omega, hcollision⟩ :=
    reduction.toy_collisionAtPair_of_incoming_segments event lowerFirst lowerSecond
      hlower hbl₁ hbl₂
  have htime : reduction.events.eventTime atom ∈
      Set.Icc 0 (associatedTransportTime data tau) := by
    rw [reduction.events.collision_time event]
    exact (reduction.events.collisionEquiv event).time_mem_window
  let bridge := Definition715PhysicalAffineContactBridge.ofCollisionAtPair_of_strict
    (z := ((reduction.segmentPieceEquiv lowerFirst).1.toyVirtualPhase,
      (reduction.segmentPieceEquiv lowerSecond).1.toyVirtualPhase))
    reduction.epsilon_pos hcollision
    (toy_collisionCoefficient_lt_zero_of_admissibleOn
      reduction.trajectoryAdmissible htime hcollision)
    (reduction.toy_segment_phase_at_collision event lowerFirst hbl₁)
    (reduction.toy_segment_phase_at_collision event lowerSecond hbl₂)
  have howner₁ : (reduction.segmentPieceEquiv lowerFirst).1.particle =
      (reduction.segmentPieceEquiv upperFirst).1.particle :=
    reduction.sameLine_sameParticle lowerFirst upperFirst
      ⟨_, M.mem_maximalOvSegmentOf _, _, M.mem_maximalOvSegmentOf _,
        presentation.first_serial.2.2⟩
  have howner₂ : (reduction.segmentPieceEquiv lowerSecond).1.particle =
      (reduction.segmentPieceEquiv upperSecond).1.particle :=
    reduction.sameLine_sameParticle lowerSecond upperSecond
      ⟨_, M.mem_maximalOvSegmentOf _, _, M.mem_maximalOvSegmentOf _,
        presentation.second_serial.2.2⟩
  have htop₁ : (reduction.segmentPieceEquiv upperFirst).1.ApproachesTimeFromSide
      .top (reduction.events.eventTime atom) := by
    rw [show reduction.events.eventTime atom = (reduction.events.collisionEquiv event).time from
      reduction.events.collision_time event]
    exact (reduction.collision_incidence event upperFirst .top hul₁).1
  have htop₂ : (reduction.segmentPieceEquiv upperSecond).1.ApproachesTimeFromSide
      .top (reduction.events.eventTime atom) := by
    rw [show reduction.events.eventTime atom = (reduction.events.collisionEquiv event).time from
      reduction.events.collision_time event]
    exact (reduction.collision_incidence event upperSecond .top hul₂).1
  have hout₁ := (reduction.segmentPieceEquiv upperFirst).1.toy_freeTransport_eq_of_outgoing_limit
    htop₁ (by simpa only [howner₁] using hcollision.outgoing.fst_nhds)
  have hout₂ := (reduction.segmentPieceEquiv upperSecond).1.toy_freeTransport_eq_of_outgoing_limit
    htop₂ (by simpa only [howner₂] using hcollision.outgoing.snd_nhds)
  have hpairs :
      (Kinetic.freeTransport (reduction.toyAtomTime atom)
        (presentation.outgoingPhasePair reduction.toyEdgePhase).1,
       Kinetic.freeTransport (reduction.toyAtomTime atom)
        (presentation.outgoingPhasePair reduction.toyEdgePhase).2) =
      phaseCollisionMap
        (gamma (reduction.events.eventTime atom) (reduction.segmentPieceEquiv lowerFirst).1.particle)
        (gamma (reduction.events.eventTime atom) (reduction.segmentPieceEquiv lowerSecond).1.particle)
        omega := by
    apply Prod.ext
    · simpa only [← howner₁, toyAtomTime, event, toyEdgePhase, upperFirst, M,
        RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair] using hout₁
    · simpa only [← howner₂, toyAtomTime, event, toyEdgePhase, upperSecond, M,
        RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair] using hout₂
  have hserial := bridge.collisionOutput_at_event
  have heq := hpairs.trans hserial.symm
  have hback := congrArg
    (fun output : PhasePoint d × PhasePoint d =>
      (Kinetic.freeTransport (-(reduction.toyAtomTime atom)) output.1,
        Kinetic.freeTransport (-(reduction.toyAtomTime atom)) output.2)) heq
  simpa only [toyAtomTime, event, toyEdgePhase, lowerFirst, lowerSecond, M,
    RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero] using hback

end AssociatedTopologicalReduction
end
end Boltzmann.Molecule
