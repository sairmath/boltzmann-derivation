module

public import Boltzmann.Estimates.PhysicalGaussianClassicalSolution
public import Boltzmann.Estimates.MildGaussianBolNormBound

/-!
# Ordinary Bol control of the same actual Gaussian solution

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially norm (1.15) and the density comparison after (A.10).
The actual local constructor supplies the SAME positive numerical horizon
before initial data, the SAME global density q and derivative field D,
and both genuine finite interval-classical and interval-mild records.

Every existing output field is retained. The only added hypotheses are
the explicit literal unit-ball lattice cover, before data, and finiteness
of the ORIGINAL initial ordinary norm at beta0. Slice measurability is
derived from joint measurability; spatial continuity comes from the
retained actual Lipschitz bound. The base-weight condition at the SAME
endpoint discharges the generic finite-norm theorem with the actual mild
record, unchanged schedule and pointwise cap.

Thus the ordinary norm is genuinely bounded uniformly on this closed
interval, not assumed finite or transferred from a different solution.
No density, derivative or horizon is chosen again. No Gaussian reserve,
derivative continuity, old/new solution identification, gradient Bol norm
or global-existence claim is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- The SAME constructed classical/mild Gaussian solution retains every
previous field and has a proved uniform finite ordinary Bol norm from
the original initial norm alone. -/
theorem exists_pos_physicalGaussianLimit_classical_solution_bolNorm_bounded
    {d : ℕ} {A0 A B0 B b c beta0 r sigma : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A) (hB0 : 0 ≤ B0) (hBmargin : B0 < B)
    (hr : 0 < r) (hrs : r < sigma) (hsigma : sigma < 1)
    (hcover : LatticeBallsCover d) :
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
        bolNorm beta0 initial ≠ ⊤ →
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
          IntervalMildBoltzmannSolution T initial q ∧
          (let theta := c/(8*T)
           let F := 1 + ENNReal.ofReal (Real.exp theta) * dyadicBolLocalizationCoefficient theta d
           let K := 4 * collisionLocalizationMass b d * ENNReal.ofReal A *
             ENNReal.ofReal ((2/Real.sqrt c)*Real.exp theta) * weightedLatticeDyadicCoefficient theta d
           ∀ t ∈ Icc 0 T,
             bolNorm (beta0-c*t) (q t) ≤
               ENNReal.ofReal (2 * (F * bolNorm beta0 initial).toReal *
                 Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T)) ∧
             bolNorm (beta0-c*t) (q t) ≠ ⊤) := by
  obtain ⟨T, hT, hbase, hconstruct⟩ :=
    exists_pos_physicalGaussianLimit_classical_solution
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin hr hrs hsigma
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound initialDiff initialDerivativeBound initialNormFinite
  obtain ⟨q, D, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition,
    hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual,
    hclassical, hmild⟩ :=
    hconstruct initial hi initialBound initialDiff initialDerivativeBound
  have hqmeas (s : ℝ) (_hs : s ∈ Icc 0 T) : Measurable (q s) :=
    hqjoint.comp measurable_prodMk_left
  have hspace (s : ℝ) (hs : s ∈ Icc 0 T) (v : Velocity d) :
      Continuous (fun x : Position d => (q s (x,v)).toReal) :=
    (hspatial s hs v).continuous
  have hnorm := hmild.bolNorm_uniformly_bounded_of_initial_finite_gaussian
    hT hb hc (hbase T ⟨hT.le, le_rfl⟩) hcover hqmeas hspace hchar hqcap initialNormFinite
  exact ⟨q, D, hqjoint, hqfinite, hqoutside, hqinitial, hqcap, hqconv,
    hiter, hrate, hfixed, hchar, hspatial, hspatialB, htimePosition,
    hDjoint, hDoutside, hDinitial, hDcap, hDconv, hDrate, hDuniform, hDactual,
    hclassical, hmild, hnorm⟩

end

end Boltzmann.Kinetic
