module

public import Boltzmann.HardSphere.AlexanderOriginalOrdinaryQuotientContinuity
public import Boltzmann.HardSphere.AlexanderOriginalRealTimeVolume

/-!
# Genuine real-time trajectories in the ordinary collision quotient

This module projects the actual all-real-time phase path to the existing
ordinary collision quotient. Its continuity is proved on genuine translated
original suffixes, not by declaring the discontinuous incoming phase path
Euclidean-continuous. The almost-everywhere corollary uses the constructed
physical flow and its already proved original trajectory conclusion.

The quotient carrier and the trajectory bridge retain disjoint simultaneous
contacts. Matching is derived from the literal original laws, not assumed
as a no-simultaneity certificate. No smooth atlas or residual good domain
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- The actual real-time original state as an ordinary nonoverlapping
configuration. The source physical laws prove both subtype properties;
no ordinary-locus or no-simultaneity certificate is assumed. -/
def RealTimeOriginalHardSphereTrajectory.alexanderOrdinaryConfigurationAt
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε) (t : ℝ) :
    AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨Γ t, original.remainsNonoverlapping t⟩, by
    have ordinary := (original.restrictFrom t).alexanderOrdinaryCollisionState_of_original hε 0
    simpa only [realTimeTrajectoryRestrictFrom, NNReal.coe_zero, add_zero] using ordinary⟩

/-- The ordinary real-time lift has the literal incoming phase value. -/
theorem RealTimeOriginalHardSphereTrajectory.coe_alexanderOrdinaryConfigurationAt
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε) (t : ℝ) :
    (original.alexanderOrdinaryConfigurationAt hε t).1.1 = Γ t := rfl

/-- The genuine original real-time path projected by the actual elastic
gluing relation. Real physical time and incoming values are unchanged. -/
def RealTimeOriginalHardSphereTrajectory.alexanderCollisionQuotientTrajectory
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε) :
    ℝ → AlexanderCollisionQuotient d N ε hε :=
  fun t => alexanderCollisionQuotientMk hε
    (original.alexanderOrdinaryConfigurationAt hε t)

/-- The actual real-time original path is continuous in the genuine
collision quotient. Every observation is treated inside an actual
translated original suffix beginning strictly before that observation. -/
theorem RealTimeOriginalHardSphereTrajectory.continuous_alexanderCollisionQuotientTrajectory
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε) :
    Continuous (original.alexanderCollisionQuotientTrajectory hε) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let a : ℝ := t - 1
  let suffix := original.restrictFrom a
  let q := suffix.alexanderCollisionQuotientTrajectoryOfOriginal hε
  have suffixContinuous : Continuous q :=
    suffix.continuous_alexanderCollisionQuotientTrajectoryOfOriginal hε
  have shifted : Continuous (fun s : ℝ => q (s - a).toNNReal) :=
    suffixContinuous.comp (by fun_prop)
  have near : ∀ᶠ s : ℝ in 𝓝 t, a < s :=
    Ioi_mem_nhds (show a < t by dsimp [a]; linarith)
  have same : original.alexanderCollisionQuotientTrajectory hε =ᶠ[𝓝 t]
      (fun s : ℝ => q (s - a).toNNReal) := by
    filter_upwards [near] with s hs
    apply congrArg (alexanderCollisionQuotientMk hε)
    apply Subtype.ext
    apply Subtype.ext
    change Γ s = Γ (a + ((s - a).toNNReal : ℝ))
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.le)]
    congr 1
    ring
  exact shifted.continuousAt.congr_of_eventuallyEq same

/-- Almost every nonoverlapping initial state has its actual constructed
real-time path continuously projected to the ordinary collision quotient.
The literal original laws are a conclusion, not an assumption of this
Euclidean existence corollary, and no no-simultaneity premise is added. -/
theorem alexanderOriginalRealTimeFlow_quotientContinuous_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃ original : RealTimeOriginalHardSphereTrajectory ε
          (fun t => alexanderOriginalRealTimeFlow hε t Z),
        Continuous (original.alexanderCollisionQuotientTrajectory hε) := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) hd hε] with Z original
  exact ⟨original, original.continuous_alexanderCollisionQuotientTrajectory hε⟩

end Boltzmann.HardSphere
