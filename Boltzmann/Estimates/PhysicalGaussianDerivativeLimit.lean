module

public import Boltzmann.Estimates.PhysicalGaussianDerivativeCauchy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# The measurable derivative limit of the actual physical iteration

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the spatial differentiation following (A.10). The actual
coupled derivative Cauchy theorem supplies one horizon before initial
data. Its canonical derivative fields are zero outside that interval;
the actual admitted differentiability makes each field jointly measurable.

Completeness supplies a pointwise CLM limit, and the measurable-limit
argument proves joint measurability of that SAME field. Its Gaussian cap,
exact initial derivative, and weighted geometric tail are proved from
the actual sequence. The tail yields uniform convergence in ALL positions
for every fixed admitted time and velocity, not an assumed uniform limit.

Finally the true uniform-derivative theorem identifies this field as the
derivative of ANY specified pointwise value limit of the actual iterates.
That conditional consumer requires genuine pointwise value convergence,
not derivative continuity. No additional density is chosen and no
existing density, horizon, equation, or ordinary Bol norm is identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem weighted_norm_sub_le_geometric_tail
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℕ → V} {a : V} {W C rho : ℝ}
    (hW : 0 ≤ W) (hrho : rho < 1)
    (hstep : ∀ n : ℕ, W * ‖u (n+1)-u n‖ ≤ C * rho^n)
    (hlimit : Tendsto u atTop (𝓝 a)) (n : ℕ) :
    W * ‖u n-a‖ ≤ C * rho^n / (1-rho) := by
  have hdist (k : ℕ) : dist (W • u k) (W • u (k+1)) ≤ C*rho^k := by
    rw [dist_eq_norm, ← smul_sub W (u k) (u (k+1)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hW, norm_sub_rev]
    exact hstep k
  have hscaled : Tendsto (fun k : ℕ => W • u k) atTop (𝓝 (W • a)) :=
    tendsto_const_nhds.smul hlimit
  have htail := dist_le_of_le_geometric_of_tendsto rho C hrho hdist hscaled n
  rw [dist_eq_norm, ← smul_sub W (u n) a, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hW] at htail
  exact htail

/-- The SAME actual derivative sequence has one jointly measurable
Gaussian limit with an explicit weighted tail and genuine uniform spatial
convergence. The final field applies only to a specified actual pointwise
value limit; it chooses no new density and requires no derivative continuity. -/
theorem exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_derivative_limit
    {d : ℕ} {A0 A B0 B b c beta0 r sigma : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A) (hB0 : 0 ≤ B0) (hBmargin : B0 < B)
    (hr : 0 < r) (hrs : r < sigma) (hsigma : sigma < 1) :
    ∃ T : ℝ, 0 < T ∧ (∀ s ∈ Icc 0 T, b ≤ beta0-c*s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        (∀ z : PhasePoint d,
          DifferentiableAt ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1) →
        (∀ z : PhasePoint d,
          ‖fderiv ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1‖ ≤
            B0 * Real.exp (-beta0 * ‖z.2‖ ^ 2)) →
        ∃ D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ,
          Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2) ∧
          (∀ t : ℝ, t ∉ Icc 0 T → ∀ z : PhasePoint d, D t z = 0) ∧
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
          ∀ t ∈ Icc 0 T, ∀ v : Velocity d, ∀ q : Position d → ℝ,
            (∀ x : Position d,
              Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate initial n t (x,v)).toReal)
                atTop (𝓝 (q x))) →
            ∀ x : Position d, HasFDerivAt q (D t (x,v)) x := by
  classical
  obtain ⟨T, hT, hbase, hsequence⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_cauchy
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin hr hrs hsigma
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound initialDiff initialDerivativeBound
  obtain ⟨hiter, _hgeomV, hgeomD, hCauchy⟩ :=
    hsequence initial hi initialBound initialDiff initialDerivativeBound
  let F : ℕ → (ℝ × PhasePoint d) → Position d →L[ℝ] ℝ := fun n p =>
    intervalSpatialFDeriv T (physicalFrozenGainLossIterate initial n) p.1 p.2
  have hFm (n : ℕ) : Measurable (F n) :=
    measurable_intervalSpatialFDeriv (hiter n).1 (fun t ht z => ((hiter n).2.2.2 t ht z).1)
  have hFCauchy (p : ℝ × PhasePoint d) : CauchySeq (fun n : ℕ => F n p) := by
    by_cases hp : p.1 ∈ Icc 0 T
    · simpa only [F, intervalSpatialFDeriv, ite_eq_left hp] using hCauchy p.1 hp p.2
    · simpa only [F, intervalSpatialFDeriv, ite_eq_right hp] using
        (cauchySeq_const (0 : Position d →L[ℝ] ℝ) : CauchySeq (fun _ : ℕ => (0 : Position d →L[ℝ] ℝ)))
  choose L hL using fun p : ℝ × PhasePoint d => cauchySeq_tendsto_of_complete (hFCauchy p)
  have hLm : Measurable L := measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hL)
  let D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ := fun t z => L (t,z)
  have houtside (t : ℝ) (ht : t ∉ Icc 0 T) (z : PhasePoint d) : D t z = 0 := by
    apply tendsto_nhds_unique (hL (t,z))
    simpa only [F, intervalSpatialFDeriv, ite_eq_right ht] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Position d →L[ℝ] ℝ)) atTop (𝓝 0))
  have hconv (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      Tendsto (fun n : ℕ => fderiv ℝ (fun x : Position d =>
        (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1)
        atTop (𝓝 (D t z)) := by
    simpa only [F, intervalSpatialFDeriv, ite_eq_left ht] using hL (t,z)
  have hcap (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      ‖D t z‖ ≤ B * Real.exp (-(beta0-c*t)*‖z.2‖^2) :=
    le_of_tendsto' (hconv t ht z).norm (fun n => ((hiter n).2.2.2 t ht z).2)
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hinitial (z : PhasePoint d) :
      D 0 z = fderiv ℝ (fun x : Position d => (initial (x,z.2)).toReal) z.1 := by
    apply tendsto_nhds_unique (hconv 0 hzero z)
    have heq (n : ℕ) : (fun x : Position d =>
        (physicalFrozenGainLossIterate initial n 0 (x,z.2)).toReal) =
        (fun x : Position d => (initial (x,z.2)).toReal) := by
      funext x
      rw [(hiter n).2.1 (x,z.2)]
    simp only [heq]
    exact tendsto_const_nhds
  have htail (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      Real.exp ((beta0-c*t)*‖z.2‖^2) *
        ‖fderiv ℝ (fun x : Position d =>
          (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1 - D t z‖ ≤
            (2*B+2*A/(sigma-r))*sigma^n/(1-sigma) :=
    weighted_norm_sub_le_geometric_tail (Real.exp_nonneg _) hsigma
      (fun k => hgeomD k t ht z) (hconv t ht z) n
  have hscalar : Tendsto (fun n : ℕ => (2*B+2*A/(sigma-r))*sigma^n/(1-sigma)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (hr.le.trans hrs.le) hsigma
    simpa only [mul_zero, zero_div] using
      (tendsto_const_nhds.mul hpow).div_const (1-sigma)
  have huniform (t : ℝ) (ht : t ∈ Icc 0 T) (v : Velocity d) :
      TendstoUniformly (fun n : ℕ => fun x : Position d =>
        fderiv ℝ (fun y : Position d =>
          (physicalFrozenGainLossIterate initial n t (y,v)).toReal) x)
        (fun x => D t (x,v)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro epsilon hepsilon
    have hevent : ∀ᶠ n : ℕ in atTop,
        (2*B+2*A/(sigma-r))*sigma^n/(1-sigma) < epsilon :=
      hscalar.eventually (gt_mem_nhds hepsilon)
    apply hevent.mono
    intro n hn x
    rw [dist_eq_norm, norm_sub_rev]
    have hweight : 1 ≤ Real.exp ((beta0-c*t)*‖v‖^2) :=
      Real.one_le_exp (mul_nonneg (hb.le.trans (hbase t ht)) (sq_nonneg _))
    exact ((le_mul_of_one_le_left (norm_nonneg _) hweight).trans (htail n t ht (x,v))).trans_lt hn
  refine ⟨D, hLm, houtside, hinitial, hcap, hconv, htail, huniform, ?_⟩
  intro t ht v q hq x
  exact hasFDerivAt_of_tendstoUniformly (huniform t ht v)
    (fun n y => ((hiter n).2.2.2 t ht (y,v)).1.hasFDerivAt) hq x

end

end Boltzmann.Kinetic
