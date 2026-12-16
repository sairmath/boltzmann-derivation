module

public import Boltzmann.HardSphere.AlexanderIncomingScatteringTopology

/-!
# Genuine originals and invariance of the same incoming raw regular set

The quotient construction provides a whole-real original, and strict incoming
injectivity identifies its initial representative with the ACTUAL raw input.
Every physical time remains in the same incoming raw carrier. The already
constructed real-time representative agrees there pointwise, not merely AE.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Every literal whole-real original has the strict incoming
orientation at every observation time, including a collision time. -/
theorem RealTimeOriginalHardSphereTrajectory.allActiveContactsStrictIncoming
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε) (t : ℝ) :
    AllActiveContactsStrictIncoming ε (Γ t) := by
  simpa only [realTimeTrajectoryRestrictFrom, NNReal.coe_zero, add_zero] using
    (original.restrictFrom t).allActiveContactsStrictIncoming positive 0

/-- Raw regular membership constructs a genuine whole-real original
through the literal input, with global unordered nonsimultaneity. The
incoming quotient injectivity theorem recovers phase equality. -/
theorem exists_original_of_mem_incomingScatteringRegularSet
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) {Z : Boltzmann.Configuration d N}
    (member : Z ∈ originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive)) :
    ∃ Γ : ℝ → Boltzmann.Configuration d N,
      RealTimeOriginalHardSphereTrajectory ε Γ ∧ RealTimeNoSimultaneousCollisions ε Γ ∧ Γ 0 = Z := by
  obtain ⟨z, phase, incoming, good⟩ :=
    (mem_originalRegularSet_incomingScattering_iff positive Z).mp member
  obtain ⟨Γ, original, unique, w, initial, represents⟩ :=
    exists_nonsimultaneousOriginal_of_mem_nonsimultaneousScatteringDomain positive good
  have incomingW : AllActiveContactsStrictIncoming ε w.1.1 := by
    rw [← initial]
    exact original.allActiveContactsStrictIncoming positive 0
  have same := alexanderCollisionQuotientMk_injOn_strictIncoming positive incomingW incoming represents
  exact ⟨Γ, original, unique, initial.trans
    ((congrArg (fun v : AlexanderOrdinaryConfiguration d N ε => v.1.1) same).trans phase)⟩

/-- The literal raw regular carrier lies in the existing physical
invariant core, derived from its constructed original rather than assumed. -/
theorem incomingScatteringRegularSet_subset_originalInvariantCarrier
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive) ⊆
      alexanderOriginalInvariantCarrier d N ε := by
  intro Z member
  obtain ⟨Γ, original, _unique, initial⟩ :=
    exists_original_of_mem_incomingScatteringRegularSet positive member
  rw [← initial]
  exact original.mem_alexanderOriginalInvariantCarrier positive 0

/-- The existing raw real-time representative agrees POINTWISE with
any genuine original through its initial raw phase. Outside the physical
core, its stationary fallback is not certified by this statement. -/
theorem RealTimeOriginalHardSphereTrajectory.rawFlow_eq
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε) (t : ℝ) :
    alexanderOriginalRealTimeFlow positive t (Γ 0) = Γ t := by
  let Z : alexanderOriginalInvariantCarrier d N ε :=
    ⟨Γ 0, original.mem_alexanderOriginalInvariantCarrier positive 0⟩
  have same := original.trajectory_eq_of_eq_at
    (alexanderOriginalRealTimeTrajectory_spec positive Z) positive 0
    (alexanderOriginalRealTimeTrajectory_zero positive Z).symm
  exact (congrFun (alexanderOriginalRealTimeFlow_eq_trajectory positive Z) t).trans
    (congrFun same t).symm

/-- Any literal original starting in the raw regular set stays in that
SAME set for all real times. Orientation at the observed phase is physical;
the genuine quotient action supplies invariant nonsimultaneous membership. -/
theorem RealTimeOriginalHardSphereTrajectory.mem_incomingScatteringRegularSet
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (initial : Γ 0 ∈ originalRegularSet d N ε
      (alexanderIncomingScatteringExceptionalSet positive)) (t : ℝ) :
    Γ t ∈ originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive) := by
  obtain ⟨z, phase, _incoming, good⟩ :=
    (mem_originalRegularSet_incomingScattering_iff positive (Γ 0)).mp initial
  apply (mem_originalRegularSet_incomingScattering_iff positive (Γ t)).mpr
  refine ⟨original.alexanderOrdinaryConfigurationAt positive t, rfl,
    original.allActiveContactsStrictIncoming positive t, ?_⟩
  have transported := alexanderNonsimultaneousScatteringQuotientDomain_mapsTo positive t good
  rw [original.quotientFlow_eq positive z phase.symm t] at transported
  exact transported

/-- Exact invariance for the unchanged actual raw representative,
not only for a quotient action or an AE-equal replacement. -/
theorem alexanderIncomingScatteringRegularSet_mapsTo
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (t : ℝ) :
    MapsTo (alexanderOriginalRealTimeFlow (d := d) (N := N) positive t)
      (originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive))
      (originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive)) := by
  intro Z member
  obtain ⟨Γ, original, _unique, initial⟩ :=
    exists_original_of_mem_incomingScatteringRegularSet positive member
  rw [← initial, original.rawFlow_eq positive t]
  exact original.mem_incomingScatteringRegularSet positive (initial.symm ▸ member) t

end Boltzmann.HardSphere
