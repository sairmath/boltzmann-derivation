module

public import Boltzmann.HardSphere.AlexanderFiniteTrajectory
public import Boltzmann.HardSphere.BFKPhysicalTrajectoryExtension
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Future-independent physical trajectory extension

Appending one actual strict incoming reflection changes neither position
nor velocity on the closed prefix ending at its new collision time. In
particular the new trajectory and the previous straight-tail trajectory
provide literally the same admissible history to any governing property.
This uses the incoming left-continuous convention, not an assumption that
the governing property ignores outgoing data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory

open scoped NNReal BigOperators

variable {N d : ℕ} {ε : ℝ} (p : PhysicalFiniteTrajectory N d ε)
  (L : ℝ) (hL : 0 < L) (i j : Fin N) (hij : i ≠ j)
  (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
  (hc : (p.position p.collisionCount + L • p.velocity p.collisionCount) i -
    (p.position p.collisionCount + L • p.velocity p.collisionCount) j = ε • ω)
  (hin : collisionCoefficient (p.velocity p.collisionCount i)
    (p.velocity p.collisionCount j) ω < 0)
  (tail : ℝ) (htail : 0 < tail)

local notation "q" => p.appendCollision L hL i j hij ω hω hc hin tail htail

/-- Appending a future collision preserves every completed cumulative time. -/
theorem appendCollision_knotTime (m : ℕ) (hm : m ≤ p.collisionCount) :
    (q).knotTime m = p.knotTime m := by
  unfold knotTime
  apply Finset.sum_congr rfl
  intro k hk
  exact p.appendCollision_flightDuration L hL i j hij ω hω hc hin tail htail k
    (lt_of_lt_of_le (Finset.mem_range.mp hk) hm)

/-- The new event occurs at the previous final vertex time plus the exact
new physical flight duration, not at the previous arbitrary tail sample. -/
theorem appendCollision_newKnotTime :
    (q).knotTime (p.collisionCount + 1) = p.knotTime p.collisionCount + L := by
  rw [knotTime, Finset.sum_range_succ]
  change (q).knotTime p.collisionCount + (q).flightDuration p.collisionCount = _
  rw [p.appendCollision_knotTime L hL i j hij ω hω hc hin tail htail _ le_rfl]
  simp [appendCollision]

/-- Every old collision retains its exact nonnegative event time. -/
theorem appendCollision_eventTime_castSucc (k : Fin p.collisionCount) :
    (q).eventTime k.castSucc = p.eventTime k := by
  apply Subtype.ext
  exact p.appendCollision_knotTime L hL i j hij ω hω hc hin tail htail (k + 1) (by omega)

/-- Exact real coordinate of the appended collision time. -/
theorem appendCollision_newEventTime :
    ((q).eventTime (Fin.last p.collisionCount) : ℝ) = p.knotTime p.collisionCount + L :=
  p.appendCollision_newKnotTime L hL i j hij ω hω hc hin tail htail

/-- The appended reflection preserves every phase point up to and including
its event: its finite ramp and strict step are both zero on that prefix. -/
theorem appendCollision_rawTrajectory_eq_of_le_eventTime
    (s : ℝ≥0) (hs : s ≤ (q).eventTime (Fin.last p.collisionCount)) :
    (q).rawTrajectory s = p.rawTrajectory s := by
  have htime := p.appendCollision_eventTime_castSucc L hL i j hij ω hω hc hin tail htail
  have hv := p.appendCollision_velocity L hL i j hij ω hω hc hin tail htail
  have hx := p.appendCollision_position L hL i j hij ω hω hc hin tail htail
  have hmax : max 0 ((s : ℝ) - ((q).eventTime (Fin.last p.collisionCount) : ℝ)) = 0 :=
    max_eq_left (sub_nonpos.mpr (by exact_mod_cast hs))
  funext a
  apply Prod.ext
  · change (q).position 0 a + (s : ℝ) • (q).velocity 0 a +
      (∑ k : Fin (p.collisionCount + 1),
        max 0 ((s : ℝ) - ((q).eventTime k : ℝ)) •
          ((q).velocity (k + 1) a - (q).velocity k a)) =
      p.position 0 a + (s : ℝ) • p.velocity 0 a +
      (∑ k : Fin p.collisionCount,
        max 0 ((s : ℝ) - (p.eventTime k : ℝ)) •
          (p.velocity (k + 1) a - p.velocity k a))
    rw [Fin.sum_univ_castSucc, hmax, zero_smul, add_zero,
      hx 0 (by omega), hv 0 (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [htime k]
    simp only [Fin.val_castSucc]
    rw [hv (k + 1) (by omega), hv k (by omega)]
  · change (q).velocity 0 a +
      (∑ k : Fin (p.collisionCount + 1),
        if (q).eventTime k < s then (q).velocity (k + 1) a - (q).velocity k a else 0) =
      p.velocity 0 a +
      (∑ k : Fin p.collisionCount,
        if p.eventTime k < s then p.velocity (k + 1) a - p.velocity k a else 0)
    rw [Fin.sum_univ_castSucc, ite_eq_right (not_lt.mpr hs), add_zero, hv 0 (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [htime k]
    simp only [Fin.val_castSucc]
    rw [hv (k + 1) (by omega), hv k (by omega)]

/-- Literal closed-history equality between the two genuine admissible
trajectories, at any time up to the appended event. -/
theorem appendCollision_prefixEquivalent (t : ℝ≥0)
    (ht : t ≤ (q).eventTime (Fin.last p.collisionCount)) :
    TrajectoryPrefixEquivalent t (q).rawTrajectory p.rawTrajectory := by
  apply trajectoryPrefixEquivalent_iff.mpr
  intro s hs
  exact p.appendCollision_rawTrajectory_eq_of_le_eventTime
    L hL i j hij ω hω hc hin tail htail s (hs.trans ht)

/-- Arbitrary history-dependent governing properties see exactly the same
history before and at the actual appended reflection. -/
theorem appendCollision_governingProperty_eq
    (Pro : ModifiedGoverningProperty d N ε) (t : ℝ≥0)
    (ht : t ≤ (q).eventTime (Fin.last p.collisionCount)) (pair : DistinctParticlePair N) :
    Pro t (admissibleHistoryOfTrajectory (q).rawTrajectory (q).rawTrajectory_admissible t) pair =
      Pro t (admissibleHistoryOfTrajectory p.rawTrajectory p.rawTrajectory_admissible t) pair := by
  exact governingProperty_eq_of_prefixEquivalent Pro (q).rawTrajectory_admissible
    p.rawTrajectory_admissible
    (p.appendCollision_prefixEquivalent L hL i j hij ω hω hc hin tail htail t ht) pair

/-- The exact modified collision gate, including pre-collision geometry,
is unchanged on the preserved closed prefix. -/
theorem appendCollision_enabled_iff
    (Pro : ModifiedGoverningProperty d N ε) (t : ℝ≥0)
    (ht : t ≤ (q).eventTime (Fin.last p.collisionCount)) (pair : DistinctParticlePair N) :
    ModifiedCollisionEnabledAt Pro (q).rawTrajectory (q).rawTrajectory_admissible t pair ↔
      ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair := by
  exact modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro (q).rawTrajectory_admissible
    p.rawTrajectory_admissible
    (p.appendCollision_prefixEquivalent L hL i j hij ω hω hc hin tail htail t ht) pair

end Boltzmann.HardSphere.BFK.PhysicalFiniteTrajectory
