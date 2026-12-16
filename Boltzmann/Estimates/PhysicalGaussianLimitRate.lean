module

public import Boltzmann.Estimates.PhysicalGaussianDensityLimit

/-!
# Weighted geometric error to the actual measurable density limit

A genuine consecutive-distance bound and actual convergence give the
geometric tail estimate for a specified scaled real sequence. The physical
consumer uses the actual C382 consecutive estimate and the actual C384
measurable limit. Their existential horizons are NOT identified: their
minimum is chosen before the initial density, and the chosen limit is
explicitly zero-masked outside this smaller interval.

The same resulting density retains joint measurability, pointwise
finiteness, exact initial value, the admitted Gaussian cap and actual
every-point convergence. The actual iteration's measurable value invariant
is retained too. No desired error or contraction bound is assumed, and no
derivative convergence, fixed-point equation, ordinary Bol norm, or
identification with another solution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- A nonnegative fixed scale preserves the genuine geometric-distance
tail estimate for a convergent real sequence. -/
theorem weighted_abs_sub_le_geometric_tail_of_tendsto
    {u : ℕ → ℝ} {a W C rho : ℝ}
    (hW : 0 ≤ W) (hrho : rho < 1)
    (hstep : ∀ n : ℕ, W * |u (n+1) - u n| ≤ C * rho ^ n)
    (hlimit : Tendsto u atTop (𝓝 a)) (n : ℕ) :
    W * |u n - a| ≤ C * rho ^ n / (1-rho) := by
  have hdist (k : ℕ) : dist (W * u k) (W * u (k+1)) ≤ C * rho ^ k := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hW, abs_sub_comm]
    exact hstep k
  have hscaled : Tendsto (fun k : ℕ => W * u k) atTop (𝓝 (W * a)) :=
    tendsto_const_nhds.mul hlimit
  have htail := dist_le_of_le_geometric_of_tendsto rho C hrho hdist hscaled n
  simpa only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hW] using htail

/-- The actual positive physical iterates converge to one measurable
Gaussian density with the explicit uniform weighted geometric error.
One common horizon is selected before every initial datum and index. -/
theorem exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_limit_rate
    {d : ℕ} {A0 A b c beta0 rho : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hmargin : A0 < A) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0 - c * s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        ∃ q : TimeDependentDensity d,
          Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2) ∧
          (∀ t : ℝ, ∀ z : PhasePoint d, q t z ≠ ⊤) ∧
          (∀ t : ℝ, t ∉ Icc 0 T → ∀ z : PhasePoint d, q t z = 0) ∧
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
          ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
              |(physicalFrozenGainLossIterate initial n t z).toReal - (q t z).toReal| ≤
                (2 * A) * rho ^ n / (1-rho) := by
  classical
  obtain ⟨Tg, hTg, hbaseg, hsequence⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_cauchy
      (d := d) hb hc hbeta hA0 hmargin hrho0 hrho1
  obtain ⟨Tl, hTl, hbasel, hlimit⟩ :=
    exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_limit
      (d := d) hb hc hbeta hA0 hmargin hrho0 hrho1
  let T := min Tg Tl
  have hT : 0 < T := lt_min hTg hTl
  have htimeg (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc 0 Tg :=
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have htimel (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc 0 Tl :=
    ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  refine ⟨T, hT, (fun t ht => hbaseg t (htimeg t ht)), ?_⟩
  intro initial hi initialBound
  obtain ⟨hiter, hgeom, hCauchy⟩ := hsequence initial hi initialBound
  obtain ⟨q0, hq0m, hq0finite, hq0outside, hq0initial, hq0cap, hq0limit⟩ :=
    hlimit initial hi initialBound
  let q : TimeDependentDensity d := fun t z => if t ∈ Icc 0 T then q0 t z else 0
  have hqeq (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) : q t z = q0 t z :=
    ite_eq_left ht
  have hqjoint : Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2) :=
    Measurable.ite (measurableSet_Icc.preimage measurable_fst) hq0m measurable_const
  have hqfinite (t : ℝ) (z : PhasePoint d) : q t z ≠ ⊤ := by
    dsimp only [q]
    split_ifs
    · exact hq0finite t z
    · exact ENNReal.zero_ne_top
  have hqconv (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate initial n t z).toReal)
        atTop (𝓝 ((q t z).toReal)) := by
    rw [hqeq t ht z]
    exact hq0limit t (htimel t ht) z
  refine ⟨q, hqjoint, hqfinite, ?_, ?_, ?_, hqconv, ?_, ?_⟩
  · intro t ht z
    exact ite_eq_right ht
  · intro z
    rw [hqeq 0 ⟨le_rfl, hT.le⟩ z]
    exact hq0initial z
  · intro t ht z
    rw [hqeq t ht z]
    exact hq0cap t (htimel t ht) z
  · intro n
    exact ⟨(hiter n).1, (hiter n).2.1,
      fun t ht z => (hiter n).2.2 t (htimeg t ht) z⟩
  · intro n t ht z
    exact weighted_abs_sub_le_geometric_tail_of_tendsto (Real.exp_nonneg _) hrho1
      (fun k => hgeom k t (htimeg t ht) z) (hqconv t ht z) n

end

end Boltzmann.Kinetic
