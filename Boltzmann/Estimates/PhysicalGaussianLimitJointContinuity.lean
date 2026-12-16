module

public import Boltzmann.Estimates.PhysicalGaussianLimitCharacteristic
public import Boltzmann.Estimates.PhysicalGaussianLimitSpatialControl
public import Boltzmann.Estimates.CharacteristicSpatialContinuity

/-!
# Joint time-position continuity of the same actual Gaussian fixed point

The minimum of the independently proved temporal-limit and spatial-control
horizons is selected BEFORE the initial density. The actual global C389
limit q is kept unchanged. It is NOT remasked at the smaller horizon:
its zero-outside property is retained with an explicitly separate larger
horizon. Thus the physical frozen-step equality remains the existing
literal equality for the same q, with no unproved restriction-invariance
step.

The specified initial datum has the actual Gaussian cap and genuine
everywhere spatial differentiability/derivative cap used by the proved
iterate invariant. Actual iterate convergence supplies the spatial-limit
theorem at each admitted time and velocity. Exact Gaussian and uniform-B
Lipschitz bounds follow for this SAME q, not for another selected limit.
Its proved every-characteristic continuity and uniform spatial bound then
give joint physical time-position continuity at every fixed velocity.

All working-interval value, convergence, rate, actual iterate, fixed-point
and characteristic fields are retained. No velocity regularity, derivative
continuity/existence of the limit, mild/classical equation, ordinary Bol
norm, or identification with an existing solution is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- One actual measurable finite Gaussian fixed point has the proved
uniform spatial Lipschitz bound and joint time-position continuity at
EVERY fixed velocity, on one pre-data positive common horizon. -/
theorem exists_pos_physicalGaussianLimit_joint_time_position_continuous
    {d : ℕ} {A0 A B0 B b c beta0 rho : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A) (hB0 : 0 ≤ B0) (hBmargin : B0 < B)
    (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0 - c * s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        (∀ z : PhasePoint d,
          DifferentiableAt ℝ (fun x : Position d => (initial (x, z.2)).toReal) z.1) →
        (∀ z : PhasePoint d,
          ‖fderiv ℝ (fun x : Position d => (initial (x, z.2)).toReal) z.1‖ ≤
            B0 * Real.exp (-beta0 * ‖z.2‖ ^ 2)) →
        ∃ q : TimeDependentDensity d,
          Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2) ∧
          (∀ t : ℝ, ∀ z : PhasePoint d, q t z ≠ ⊤) ∧
          (∃ Tzero : ℝ, T ≤ Tzero ∧
            ∀ t : ℝ, t ∉ Icc 0 Tzero → ∀ z : PhasePoint d, q t z = 0) ∧
          (∀ z : PhasePoint d, q 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            q t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2))) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate initial n t z).toReal)
              atTop (𝓝 ((q t z).toReal))) ∧
          (∀ n : ℕ,
            Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossIterate initial n p.1 p.2) ∧
            (∀ z : PhasePoint d, physicalFrozenGainLossIterate initial n 0 z = initial z) ∧
            (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
              physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
                ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2)))) ∧
          (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
              |(physicalFrozenGainLossIterate initial n t z).toReal - (q t z).toReal| ≤
                (2 * A) * rho ^ n / (1-rho)) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossStep initial q t z = q t z) ∧
          (∀ w : PhasePoint d,
            ContinuousOn (fun t : ℝ => (q t (freeTransport t w)).toReal) (Icc 0 T)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            LipschitzWith (Real.toNNReal (B * Real.exp (-(beta0-c*t) * ‖v‖ ^ 2)))
              (fun x : Position d => (q t (x,v)).toReal)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            LipschitzWith (Real.toNNReal B) (fun x : Position d => (q t (x,v)).toReal)) ∧
          ∀ v : Velocity d,
            ContinuousOn (fun p : ℝ × Position d => (q p.1 (p.2,v)).toReal)
              ((Icc 0 T) ×ˢ (univ : Set (Position d))) := by
  obtain ⟨Tc, hTc, hbasec, hlimit⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_fixedPoint_characteristic_continuous
      (d := d) hb hc hbeta hA0 hAmargin hrho0 hrho1
  obtain ⟨Ts, hTs, _hbases, hspace⟩ :=
    exists_pos_physicalGaussianLimit_spatial_lipschitz_of_iterate_tendsto
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin
  let T := min Tc Ts
  have hsubc : Icc 0 T ⊆ Icc 0 Tc := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hsubs : Icc 0 T ⊆ Icc 0 Ts := Icc_subset_Icc le_rfl (min_le_right _ _)
  refine ⟨T, lt_min hTc hTs, (fun s hs => hbasec s (hsubc hs)), ?_⟩
  intro initial hi initialBound hdiff hDcap
  obtain ⟨q, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar⟩ := hlimit initial hi initialBound
  have hspatial (t : ℝ) (ht : t ∈ Icc 0 T) (v : Velocity d) :
      LipschitzWith (Real.toNNReal (B * Real.exp (-(beta0-c*t) * ‖v‖ ^ 2)))
        (fun x : Position d => (q t (x,v)).toReal) ∧
      LipschitzWith (Real.toNNReal B) (fun x : Position d => (q t (x,v)).toReal) :=
    hspace initial hi initialBound hdiff hDcap q t (hsubs ht) v
      (fun x => hqconv t (hsubc ht) (x,v))
  have hcharacteristic (w : PhasePoint d) :
      ContinuousOn (fun t : ℝ => (q t (freeTransport t w)).toReal) (Icc 0 T) :=
    (hchar w).mono hsubc
  refine ⟨q, hqjoint, hqfinite, ⟨Tc, min_le_left _ _, hqoutside⟩, hqinitial,
    (fun t ht => hqcap t (hsubc ht)), (fun t ht => hqconv t (hsubc ht)),
    (fun n => ⟨(hiter n).1, (hiter n).2.1, fun t ht => (hiter n).2.2 t (hsubc ht)⟩),
    (fun n t ht => hrate n t (hsubc ht)), (fun t ht => hfixed t (hsubc ht)),
    hcharacteristic, (fun t ht v => (hspatial t ht v).1),
    (fun t ht v => (hspatial t ht v).2), ?_⟩
  intro v
  exact continuousOn_time_position_of_characteristic_of_uniform_spatial_lipschitz q v
    (fun x => hcharacteristic (x,v)) (fun t ht => (hspatial t ht v).2)

end

end Boltzmann.Kinetic
