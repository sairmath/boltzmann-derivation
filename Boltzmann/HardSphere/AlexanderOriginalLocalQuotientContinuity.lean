module

public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalIncoming
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalCenteredComparison
public import Boltzmann.HardSphere.AlexanderOrdinaryMatchingWindow
public import Boltzmann.HardSphere.AlexanderMatchingEndcaps
public import Boltzmann.HardSphere.AlexanderMatchingQuotientContinuity
public import Mathlib.Topology.Order.ProjIcc

/-!
# Genuine quotient continuity for a merely local original trajectory

The time carrier is the actual open source interval of the primitive
original laws. No global real-time extension is assumed or constructed.
Every interior phase has derived ordinary membership and strict incoming
contacts. Its genuine matching window agrees with the given path on a
neighborhood by literal two-sided original comparison. Joint matching
quotient continuity therefore gives continuity of the actual projected
local path, including incoming collision values and tied disjoint events.

Clamping the comparison clock only supplies a total continuous comparison
map outside that neighborhood. The proof removes the clamp on its actual
interior window before making any physical trajectory equality assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Topology
open Boltzmann.Kinetic

/-- Every active contact of a literal local original is strictly incoming
at an interior time. The sign is derived from the actual primitive laws. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.allActiveContactsStrictIncoming
    {d N : ℕ} {ε a b t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (ht : t ∈ Ioo a b) :
    AllActiveContactsStrictIncoming ε (Γ t) := by
  intro i j active
  obtain ⟨ω, collision⟩ :=
    (original.exists_collisionAtPair_iff_dist_eq hε ht active.1).mpr active.2
  rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient (Γ t) i j ω collision.contact]
  exact mul_neg_of_pos_of_neg hε (original.collisionCoefficient_lt_zero hε ht collision)

/-- The literal local original value lifted to the actual ordinary
nonoverlap subtype at an explicitly interior observation time. -/
def OriginalHardSphereTrajectoryOnOpenInterval.alexanderOrdinaryConfigurationAt
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (t : Ioo a b) : AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨Γ t.1, original.remainsNonoverlapping t.1 t.property⟩,
    original.alexanderOrdinaryCollisionState_of_original hε t.property⟩

/-- Forgetting the ordinary subtype recovers the actual incoming phase. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.coe_alexanderOrdinaryConfigurationAt
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) (t : Ioo a b) :
    (original.alexanderOrdinaryConfigurationAt hε t).1.1 = Γ t.1 := rfl

/-- The actual local original path projected by the unchanged elastic
quotient, defined on its actual open real-time source interval. -/
def OriginalHardSphereTrajectoryOnOpenInterval.alexanderCollisionQuotientTrajectory
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) : Ioo a b → AlexanderCollisionQuotient d N ε hε :=
  fun t => alexanderCollisionQuotientMk hε (original.alexanderOrdinaryConfigurationAt hε t)

/-- A merely local original trajectory is genuinely continuous after
projection to the actual collision quotient. Constructed matching germs
and literal local comparison prove this without a global extension premise. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.continuous_alexanderCollisionQuotientTrajectory
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (hε : 0 < ε) : Continuous (original.alexanderCollisionQuotientTrajectory hε) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let z := original.alexanderOrdinaryConfigurationAt hε t
  obtain ⟨m, M, δ, hδ, _carrier, domain, _roots, center⟩ :=
    exists_matchingWindow_of_strictIncoming hε z
      (original.allActiveContactsStrictIncoming hε t.property)
  let W : matchingChronologyDomain (d := d) ε (2 * δ) M :=
    ⟨configurationFreeTransport (-δ) z.1.1, domain⟩
  have centerPhase : matchingRealCandidate ε M W.1 δ = Γ t.1 := center
  obtain ⟨u, v, left, right, fullWindow, candidate⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  have horizon : (0 : ℝ) ≤ 2 * δ := by linarith only [hδ]
  let clock : Ioo a b → Icc (0 : ℝ) (2 * δ) :=
    fun s => projIcc 0 (2 * δ) horizon (δ + s.1 - t.1)
  have elapsedContinuous : Continuous (fun s : Ioo a b => δ + s.1 - t.1) := by fun_prop
  have clockContinuous : Continuous clock :=
    continuous_projIcc.comp (f := fun s : Ioo a b => δ + s.1 - t.1)
      (g := projIcc 0 (2 * δ) horizon) elapsedContinuous
  let plot : Ioo a b → AlexanderCollisionQuotient d N ε hε :=
    fun s => matchingCollisionQuotientAt hε M W (clock s)
  have plotContinuous : Continuous plot :=
    (continuous_matchingCollisionQuotientAt hε M).comp
      (f := fun s : Ioo a b => ((W, clock s) : MatchingChronologyWindow ε (2 * δ) M))
      (g := fun p : MatchingChronologyWindow (d := d) ε (2 * δ) M =>
        matchingCollisionQuotientAt hε M p.1 p.2)
      (continuous_const.prodMk clockContinuous)
  have centerTime : δ + t.1 - t.1 ∈ Ioo (0 : ℝ) (2 * δ) := by
    constructor <;> linarith only [hδ]
  have nearby : ∀ᶠ s : Ioo a b in 𝓝 t, δ + s.1 - t.1 ∈ Ioo (0 : ℝ) (2 * δ) :=
    elapsedContinuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds centerTime)
  have same : original.alexanderCollisionQuotientTrajectory hε =ᶠ[𝓝 t] plot := by
    filter_upwards [nearby] with s time
    have window : δ + s.1 - t.1 ∈ Icc (0 : ℝ) (2 * δ) := ⟨time.1.le, time.2.le⟩
    have unclamped : clock s = ⟨δ + s.1 - t.1, window⟩ := projIcc_of_mem horizon window
    have baseInside : t.1 ∈ Ioo (u - (δ - t.1)) (v - (δ - t.1)) := by
      constructor <;> linarith only [left, right, hδ]
    have observed := fullWindow window
    have observeInside : s.1 ∈ Ioo (u - (δ - t.1)) (v - (δ - t.1)) := by
      constructor <;> linarith only [observed.1, observed.2]
    have base : Γ t.1 = matchingRealCandidate ε M W.1 (δ - t.1 + t.1) := by
      rw [sub_add_cancel]
      exact centerPhase.symm
    have compared := original.eq_at_of_eq_at (candidate.translateTime (δ - t.1)) hε
      t.property baseInside s.property observeInside base
    change alexanderCollisionQuotientMk hε (original.alexanderOrdinaryConfigurationAt hε s) =
      matchingCollisionQuotientAt hε M W (clock s)
    rw [unclamped]
    apply congrArg (alexanderCollisionQuotientMk hε)
    apply Subtype.ext
    apply Subtype.ext
    change Γ s.1 = matchingRealCandidate ε M W.1 (δ + s.1 - t.1)
    have clockIdentity : δ + s.1 - t.1 = (δ - t.1) + s.1 := by ring
    rw [clockIdentity]
    exact compared
  exact plotContinuous.continuousAt.congr_of_eventuallyEq same

end Boltzmann.HardSphere
