module

public import Boltzmann.Molecule.Cutting.ToyTrajectorySerialOutput
public import Boltzmann.Molecule.Cutting.ToyGoodnessCollision
public import Mathlib.Topology.MetricSpace.Infsep

/-!
# Uniform outgoing reader separation from a fixed finite velocity range

Every original edge reader of an actual associated reduction is the affine
phase of a nonempty original trajectory piece. Its velocity therefore occurs
on that actual trajectory. At a C atom the two actual outgoing velocities
are distinct: the original incoming physical contact is strict, and the
already proved serial output reverses its normal relative velocity.

A finite set containing all trajectory velocities consequently supplies a
positive separation bound. The bound is chosen before the trajectory,
diameter, and reduction; repeated velocity values in different branches or
blocks are allowed. No trajectory existence or goodness assumption is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

namespace AssociatedTopologicalReduction

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
    {gamma : RawTrajectory d N} {tau : ℝ≥0}

/-- The velocity of every original edge reader is an actual trajectory
velocity, obtained at a point of its original nonempty piece carrier. -/
theorem toyEdgePhase_velocity_mem_of_range
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    {S : Set (Velocity d)}
    (hRange : ∀ time particle, trajectoryVelocity gamma particle time ∈ S)
    (edge : data.incidence.Edge) : (reduction.toyEdgePhase edge).2 ∈ S := by
  let piece := (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1
  obtain ⟨time, htime⟩ := piece.nonempty
  have heq := piece.toyVirtualPhase_spec.2 htime
  dsimp only at heq
  change piece.toyVirtualPhase.2 ∈ S
  rw [← heq]
  exact hRange time piece.particle

/-- Actual strict incoming contact and the literal C serial equation
exclude equal reader velocities at two distinct original top edges. -/
theorem toy_top_reader_velocity_ne
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule) (atom : data.incidence.Atom)
    {p q : data.incidence.Port}
    (hp : p ∈ data.incidence.topPortsAt atom)
    (hq : q ∈ data.incidence.topPortsAt atom)
    (hpq : data.incidence.portEdge p ≠ data.incidence.portEdge q) :
    (reduction.toyEdgePhase (data.incidence.portEdge p)).2 ≠
      (reduction.toyEdgePhase (data.incidence.portEdge q)).2 := by
  let M := data.incidence
  obtain ⟨presentation⟩ := RawIncidence.Definition73AtomBranchPresentation.nonempty M
    reduction.moleculeWellFormed.linePathWellFormed
    reduction.moleculeWellFormed.atomsHaveTwoBottomPorts atom
  let event : M.CollisionAtom := ⟨atom, hC atom⟩
  let first := M.maximalOvSegmentOf (M.portEdge presentation.bottomFirst)
  let second := M.maximalOvSegmentOf (M.portEdge presentation.bottomSecond)
  have hb₁ := (M.mem_bottomPortsAt atom presentation.bottomFirst).mp
    presentation.bottomFirst_mem
  have hb₂ := (M.mem_bottomPortsAt atom presentation.bottomSecond).mp
    presentation.bottomSecond_mem
  have hfirst : first.IncidentAtOnSide atom .bottom :=
    ⟨_, M.mem_maximalOvSegmentOf _,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, hb₁.1, hb₁.2, rfl⟩⟩
  have hsecond : second.IncidentAtOnSide atom .bottom :=
    ⟨_, M.mem_maximalOvSegmentOf _,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, hb₂.1, hb₂.2, rfl⟩⟩
  have hdistinct : first ≠ second := by
    intro heq
    have hedge : M.portEdge presentation.bottomFirst = M.portEdge presentation.bottomSecond :=
      hC.cSkeletonEdgeEquivEdge.symm.injective heq
    exact presentation.bottomFirst_ne_second
      (reduction.moleculeWellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        hedge hb₁.2 hb₂.2)
  obtain ⟨omega, bridge⟩ := reduction.toy_physicalAffineContactBridge_of_incoming_segments
    event first second hdistinct hfirst hsecond
  let input := (reduction.toyAtomTime atom,
    presentation.incomingPhasePair reduction.toyEdgePhase)
  have hnormal : definition73ContactNormal epsilon input = omega := by
    simpa only [input, toyAtomTime, toyEdgePhase, first, second, event, M,
      RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair]
      using bridge.definition73ContactNormal_eq
  have hunit : ‖definition73ContactNormal epsilon input‖ = 1 := by
    rw [hnormal]
    exact bridge.precollisional.2.1.2
  have hstrict : collisionCoefficient input.2.1.2 input.2.2.2
      (definition73ContactNormal epsilon input) < 0 := by
    rw [hnormal]
    simpa only [input, toyEdgePhase, first, second, M,
      RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair]
      using bridge.incomingCoefficient_lt_zero
  have hserial : presentation.outgoingPhasePair reduction.toyEdgePhase =
      definition73SerialOutput (M.atomKind atom) epsilon input := by
    rw [hC atom]
    exact reduction.toy_serialOutput_of_actual_C_reduction hC atom presentation
  have hbound := presentation.toy_top_velocity_distance_ge_neg_coefficient
    (hC atom) epsilon (reduction.toyEdgePhase, reduction.toyAtomTime)
    hunit hserial hp hq hpq
  exact dist_pos.mp (lt_of_lt_of_le (neg_pos.mpr hstrict) hbound)

end AssociatedTopologicalReduction

/-- A fixed finite velocity range chooses a uniform positive outgoing gap
before every actual C reduction, trajectory, and diameter. This uses the
original top ports and original affine reader without global velocity
injectivity or any assumed collision-strength lower bound. -/
theorem toy_reduction_top_velocity_gap_of_finite_range
    {d : ℕ} (S : Set (Velocity d)) (hS : S.Finite) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {N : ℕ} {data : MoleculeData} {epsilon : ℝ}
        {gamma : RawTrajectory d N} {tau : ℝ≥0}
        (reduction : AssociatedTopologicalReduction data epsilon gamma tau),
        data.incidence.IsCMolecule →
        (∀ time particle, trajectoryVelocity gamma particle time ∈ S) →
        ∀ (atom : data.incidence.Atom) (p : data.incidence.Port),
          p ∈ data.incidence.topPortsAt atom → ∀ (q : data.incidence.Port),
          q ∈ data.incidence.topPortsAt atom →
          data.incidence.portEdge p ≠ data.incidence.portEdge q →
          delta ≤ dist (reduction.toyEdgePhase (data.incidence.portEdge p)).2
            (reduction.toyEdgePhase (data.incidence.portEdge q)).2 := by
  classical
  by_cases hnontrivial : S.Nontrivial
  · refine ⟨S.infsep, hS.infsep_pos_iff_nontrivial.mpr hnontrivial, ?_⟩
    intro N data epsilon gamma tau reduction hC hRange atom p hp q hq hpq
    exact Set.infsep_le_dist_of_mem
      (reduction.toyEdgePhase_velocity_mem_of_range hRange _)
      (reduction.toyEdgePhase_velocity_mem_of_range hRange _)
      (reduction.toy_top_reader_velocity_ne hC atom hp hq hpq)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro N data epsilon gamma tau reduction hC hRange atom p hp q hq hpq
    exact False.elim ((reduction.toy_top_reader_velocity_ne hC atom hp hq hpq)
      ((Set.not_nontrivial_iff.mp hnontrivial)
        (reduction.toyEdgePhase_velocity_mem_of_range hRange _)
        (reduction.toyEdgePhase_velocity_mem_of_range hRange _)))

end
end Boltzmann.Molecule
