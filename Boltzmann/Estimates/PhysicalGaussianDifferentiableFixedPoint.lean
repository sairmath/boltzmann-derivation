module

public import Boltzmann.Estimates.PhysicalGaussianLimitJointContinuity
public import Boltzmann.Estimates.PhysicalGaussianDerivativeLimit

/-!
# Genuine spatial derivatives of the same actual Gaussian fixed point

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7
and 188--189, especially the spatial differentiation after (A.10).
The minimum of the actual fixed-point horizon and actual derivative-limit
horizon is selected BEFORE initial data. These horizons are not equated.

The global fixed-point density q is retained literally, including its
separate larger zero-extension horizon. The actual derivative limit D is
also retained literally, with its own zero-extension horizon. Neither is
remasked on the smaller working interval. Every previous fixed-point,
value, rate, spatial Lipschitz and time-position continuity field survives.

On the common interval, the proved actual iterate value convergence to
THIS q supplies the final consumer of the derivative-limit theorem.
Consequently D is the genuine spatial derivative of THIS q at EVERY
position and velocity, including time zero. The derivative is jointly
measurable and retains its Gaussian cap and actual geometric convergence.
No derivative continuity, new density, assumed value convergence, ordinary
Bol norm, mild/classical equation, or old-solution identification is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The SAME actual Gaussian fixed point has a jointly measurable genuine
spatial derivative, with its proved Gaussian cap and actual uniform
derivative convergence, on one positive pre-data common horizon. -/
theorem exists_pos_physicalGaussianLimit_differentiable_fixedPoint
    {d : ℕ} {A0 A B0 B b c beta0 r sigma : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A) (hB0 : 0 ≤ B0) (hBmargin : B0 < B)
    (hr : 0 < r) (hrs : r < sigma) (hsigma : sigma < 1) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0-c*s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        (∀ z : PhasePoint d,
          DifferentiableAt ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1) →
        (∀ z : PhasePoint d,
          ‖fderiv ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1‖ ≤
            B0 * Real.exp (-beta0 * ‖z.2‖ ^ 2)) →
        ∃ q : TimeDependentDensity d, ∃ D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ,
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
                (2*A)*r^n/(1-r)) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossStep initial q t z = q t z) ∧
          (∀ w : PhasePoint d,
            ContinuousOn (fun t : ℝ => (q t (freeTransport t w)).toReal) (Icc 0 T)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            LipschitzWith (Real.toNNReal (B * Real.exp (-(beta0-c*t)*‖v‖^2)))
              (fun x : Position d => (q t (x,v)).toReal)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            LipschitzWith (Real.toNNReal B) (fun x : Position d => (q t (x,v)).toReal)) ∧
          (∀ v : Velocity d,
            ContinuousOn (fun p : ℝ × Position d => (q p.1 (p.2,v)).toReal)
              ((Icc 0 T) ×ˢ (univ : Set (Position d)))) ∧
          Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2) ∧
          (∃ Tderivative : ℝ, T ≤ Tderivative ∧
            ∀ t : ℝ, t ∉ Icc 0 Tderivative → ∀ z : PhasePoint d, D t z = 0) ∧
          (∀ z : PhasePoint d,
            D 0 z = fderiv ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            ‖D t z‖ ≤ B * Real.exp (-(beta0-c*t)*‖z.2‖^2)) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Tendsto (fun n : ℕ => fderiv ℝ (fun x : Position d =>
              (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1)
              atTop (𝓝 (D t z))) ∧
          (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Real.exp ((beta0-c*t)*‖z.2‖^2) *
              ‖fderiv ℝ (fun x : Position d =>
                (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1 - D t z‖ ≤
                  (2*B+2*A/(sigma-r))*sigma^n/(1-sigma)) ∧
          (∀ t ∈ Icc 0 T, ∀ v : Velocity d,
            TendstoUniformly (fun n : ℕ => fun x : Position d =>
              fderiv ℝ (fun y : Position d =>
                (physicalFrozenGainLossIterate initial n t (y,v)).toReal) x)
              (fun x => D t (x,v)) atTop) ∧
          ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            HasFDerivAt (fun x : Position d => (q t (x,z.2)).toReal) (D t z) z.1 := by
  obtain ⟨Tq, hTq, hbaseq, hfixedPoint⟩ :=
    exists_pos_physicalGaussianLimit_joint_time_position_continuous
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin hr (hrs.trans hsigma)
  obtain ⟨Td, hTd, _hbased, hderivativeLimit⟩ :=
    exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_derivative_limit
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin hr hrs hsigma
  let T := min Tq Td
  have hsubq : Icc 0 T ⊆ Icc 0 Tq := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hsubd : Icc 0 T ⊆ Icc 0 Td := Icc_subset_Icc le_rfl (min_le_right _ _)
  refine ⟨T, lt_min hTq hTd, (fun s hs => hbaseq s (hsubq hs)), ?_⟩
  intro initial hi initialBound initialDiff initialDerivativeBound
  obtain ⟨q, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition⟩ :=
    hfixedPoint initial hi initialBound initialDiff initialDerivativeBound
  obtain ⟨D, hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual⟩ :=
    hderivativeLimit initial hi initialBound initialDiff initialDerivativeBound
  obtain ⟨Tzero, hTzero, hqzero⟩ := hqoutside
  refine ⟨q, D, hqjoint, hqfinite,
    ⟨Tzero, (min_le_left _ _).trans hTzero, hqzero⟩, hqinitial,
    (fun t ht => hqcap t (hsubq ht)), (fun t ht => hqconv t (hsubq ht)),
    (fun n => ⟨(hiter n).1, (hiter n).2.1, fun t ht => (hiter n).2.2 t (hsubq ht)⟩),
    (fun n t ht => hrate n t (hsubq ht)), (fun t ht => hfixed t (hsubq ht)),
    (fun w => (hchar w).mono hsubq), (fun t ht => hspatial t (hsubq ht)),
    (fun t ht => hspatialB t (hsubq ht)),
    (fun v => (htimePosition v).mono (prod_mono hsubq Subset.rfl)), hDjoint,
    ⟨Td, min_le_right _ _, hDoutside⟩, hDinitial,
    (fun t ht => hDcap t (hsubd ht)), (fun t ht => hDconv t (hsubd ht)),
    (fun n t ht => hDrate n t (hsubd ht)), (fun t ht => hDuniform t (hsubd ht)), ?_⟩
  intro t ht z
  exact hDactual t (hsubd ht) z.2 (fun x => (q t (x,z.2)).toReal)
    (fun x => hqconv t (hsubq ht) (x,z.2)) z.1

end

end Boltzmann.Kinetic
