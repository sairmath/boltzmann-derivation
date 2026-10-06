module

public import Boltzmann.Estimates.PhysicalGaussianIterateCauchy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# A measurable Gaussian density limit of the actual positive iteration

The horizon is the previously proved actual-iteration Cauchy horizon,
chosen before the initial density. Outside this one closed interval the
real iterates are set to zero. These globally jointly measurable functions
are Cauchy at EVERY ambient time and phase point. Completeness supplies
pointwise limits, and the measurable pointwise-limit theorem proves
measurability of that SAME selected real function.

Nonnegativity and the actual Gaussian bound pass to the limit through
closed inequalities. Packaging by `ofReal` is then exact, everywhere
finite, and preserves the original initial density, whose finiteness is
proved from its actual initial cap. Convergence holds at every admitted
point, not merely almost everywhere. No derivative convergence, fixed
point, mild equation, ordinary Bol bound, or identification with another
solution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- On one positive horizon selected before the initial datum, the actual
positive physical iterates converge everywhere to a jointly measurable,
finite nonnegative density with the same Gaussian cap and exact initial
value. The limit is zero outside that horizon. -/
theorem exists_pos_physicalFrozenGainLossIterate_measurable_gaussian_limit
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
          ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            Tendsto (fun n : ℕ => (physicalFrozenGainLossIterate initial n t z).toReal)
              atTop (𝓝 ((q t z).toReal)) := by
  classical
  obtain ⟨T, hT, hbase, hsequence⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_cauchy
      (d := d) hb hc hbeta hA0 hmargin hrho0 hrho1
  refine ⟨T, hT, hbase, ?_⟩
  intro initial hi initialBound
  obtain ⟨hiter, hgeom, hCauchy⟩ := hsequence initial hi initialBound
  have hA : 0 ≤ A := hA0.trans hmargin.le
  let F : ℕ → (ℝ × PhasePoint d) → ℝ := fun n p =>
    if p.1 ∈ Icc 0 T then (physicalFrozenGainLossIterate initial n p.1 p.2).toReal else 0
  have hset : MeasurableSet {p : ℝ × PhasePoint d | p.1 ∈ Icc 0 T} :=
    measurableSet_Icc.preimage measurable_fst
  have hFm (n : ℕ) : Measurable (F n) :=
    (hiter n).1.ennreal_toReal.piecewise hset measurable_const
  have hFCauchy (p : ℝ × PhasePoint d) : CauchySeq (fun n : ℕ => F n p) := by
    by_cases hp : p.1 ∈ Icc 0 T
    · simpa only [F, ite_eq_left hp] using hCauchy p.1 hp p.2
    · simpa only [F, ite_eq_right hp] using (cauchySeq_const (0 : ℝ) :
        CauchySeq (fun _ : ℕ => (0 : ℝ)))
  choose L hL using fun p : ℝ × PhasePoint d => cauchySeq_tendsto_of_complete (hFCauchy p)
  have hLm : Measurable L :=
    measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hL)
  have hLnonneg (p : ℝ × PhasePoint d) : 0 ≤ L p := by
    apply ge_of_tendsto' (hL p)
    intro n
    dsimp only [F]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hLoutside (t : ℝ) (ht : t ∉ Icc 0 T) (z : PhasePoint d) : L (t, z) = 0 := by
    apply tendsto_nhds_unique (hL (t, z))
    simpa only [F, ite_eq_right ht] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hLcap (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      L (t, z) ≤ A * Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2) := by
    apply le_of_tendsto' (hL (t, z))
    intro n
    have hcap := (hiter n).2.2 t ht z
    have hRfinite : ENNReal.ofReal A *
        ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfinite := ne_top_of_le_ne_top hRfinite hcap
    have hreal := (ENNReal.toReal_le_toReal hfinite hRfinite).2 hcap
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
    simpa only [F, ite_eq_left ht] using hreal
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hLinitial (z : PhasePoint d) : L (0, z) = (initial z).toReal := by
    apply tendsto_nhds_unique (hL (0, z))
    have heq : (fun n : ℕ => F n (0, z)) = (fun _ : ℕ => (initial z).toReal) := by
      funext n
      simp only [F, ite_eq_left hzero, (hiter n).2.1 z]
    rw [heq]
    exact tendsto_const_nhds
  let q : TimeDependentDensity d := fun t z => ENNReal.ofReal (L (t, z))
  have hqreal (t : ℝ) (z : PhasePoint d) : (q t z).toReal = L (t, z) :=
    ENNReal.toReal_ofReal (hLnonneg (t, z))
  refine ⟨q, ENNReal.measurable_ofReal.comp hLm, (fun _ _ => ENNReal.ofReal_ne_top),
    ?_, ?_, ?_, ?_⟩
  · intro t ht z
    change ENNReal.ofReal (L (t, z)) = 0
    rw [hLoutside t ht z, ENNReal.ofReal_zero]
  · intro z
    have hfinite : initial z ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (initialBound z)
    change ENNReal.ofReal (L (0, z)) = initial z
    rw [hLinitial z, ENNReal.ofReal_toReal hfinite]
  · intro t ht z
    change ENNReal.ofReal (L (t, z)) ≤ _
    rw [← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (hLcap t ht z)
  · intro t ht z
    rw [hqreal]
    simpa only [F, ite_eq_left ht] using hL (t, z)

end

end Boltzmann.Kinetic
