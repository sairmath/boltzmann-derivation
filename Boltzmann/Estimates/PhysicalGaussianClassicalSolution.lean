module

public import Boltzmann.Estimates.PhysicalGaussianDifferentiableFixedPoint
public import Boltzmann.Estimates.PhysicalFixedPointCharacteristicEquation

/-!
# Actual local Gaussian classical and mild solution with genuine derivatives

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual collision equation (1.13) and Duhamel identity (A.6).
The already constructed physical differentiable fixed point supplies
ONE positive numerical horizon BEFORE the initial density. That exact
horizon, the SAME global q and derivative D, and every retained field
are preserved here. Neither function is reselected or remasked.

The unchanged admitted schedule reserve gives the fixed positive-base
Gaussian cap required by the actual reverse fixed-point theorem.
Initial finiteness follows from the original pointwise initial cap,
before ENN initial recovery. The already proved fixed point, joint
regularity and genuine physical Gaussian inputs therefore give both
the finite interval-characteristic equation and actual interval-mild
identity for THIS q, without an equation or desired time-L1 premise.

The whole derivative and value convergence tuple survives unchanged,
including honest separate larger zero-extension horizons. No derivative
continuity, new reserve, ordinary spatial Bol-norm finiteness, global
existence or identification of unspecified weak solution conventions
is inferred. The constructed interval is positive, and its closed
endpoints, exact initial datum and original physical measures remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The SAME actual differentiable Gaussian fixed point is a genuine
finite interval-classical and interval-mild solution, preserving every
previous field and its original pre-data horizon. -/
theorem exists_pos_physicalGaussianLimit_classical_solution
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
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            HasFDerivAt (fun x : Position d => (q t (x,z.2)).toReal) (D t z) z.1) ∧
          FiniteIntervalClassicalBoltzmannSolution T initial q ∧
          IntervalMildBoltzmannSolution T initial q := by
  obtain ⟨T, hT, hbase, hconstruct⟩ :=
    exists_pos_physicalGaussianLimit_differentiable_fixedPoint
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin hr hrs hsigma
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound initialDiff initialDerivativeBound
  obtain ⟨q, D, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition,
    hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual⟩ :=
    hconstruct initial hi initialBound initialDiff initialDerivativeBound
  have initialFinite (z : PhasePoint d) : initial z ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (initialBound z)
  have sourceBase (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) := by
    refine (hqcap s hs z).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hbase s hs)) (sq_nonneg _)
  have hsolution := finiteIntervalClassical_and_intervalMild_of_physicalFixedPoint
    hT.le hqjoint hb sourceBase htimePosition initialFinite hfixed
  exact ⟨q, D, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition,
    hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual,
    hsolution.1, hsolution.2⟩

end

end Boltzmann.Kinetic
