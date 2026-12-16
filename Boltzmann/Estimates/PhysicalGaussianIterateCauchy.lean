module

public import Boltzmann.Estimates.PhysicalFrozenGainLossIterates
public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianStability
public import Boltzmann.Estimates.PhysicalGaussianInvariantTime
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric differences and pointwise Cauchy property of actual iterates

The sequence is the actual positive physical frozen iteration, with its
literal transported seed and SAME initial density at every successor.
One interval is selected before the initial datum and all indices, by
intersecting the proved value horizon and one numerical stability horizon.
No extra iteration-weight reserve is spent.

Actual iterate measurability, exact zero-time values, and Gaussian caps
come from the proved value induction. They supply all physical/time L1
requirements of the actual step stability theorem. Consecutive weighted
differences then decay geometrically by induction. Summable geometric
distances give a genuine Cauchy sequence at EVERY admitted phase point.
No Cauchy/contraction hypothesis, derivative limit, ordinary Bol bound,
mild equation, or identification with an existing solution is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem finite_and_weighted_real_le_of_gaussian
    {q : ℝ≥0∞} {A w : ℝ} (hA : 0 ≤ A)
    (hq : q ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-w))) :
    q ≠ ⊤ ∧ Real.exp w * q.toReal ≤ A := by
  have hR : ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-w)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfinite := ne_top_of_le_ne_top hR hq
  have hreal := (ENNReal.toReal_le_toReal hfinite hR).2 hq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hreal
  refine ⟨hfinite, ?_⟩
  calc
    _ ≤ Real.exp w * (A * Real.exp (-w)) := mul_le_mul_of_nonneg_left hreal (Real.exp_nonneg _)
    _ = A := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem gaussian_le_of_weighted_real_le
    {u C w : ℝ} (h : Real.exp w * u ≤ C) : u ≤ C * Real.exp (-w) := by
  calc
    u = (Real.exp w * u) * Real.exp (-w) := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

/-- Choose one positive horizon before all initial data and indices. The
actual value invariant is retained, actual consecutive weighted differences
have the explicit geometric bound, and every admitted real-valued iterate
sequence is genuinely Cauchy. No properties of a limit are asserted. -/
theorem exists_pos_physicalFrozenGainLossIterate_gaussian_cauchy
    {d : ℕ} {A0 A b c beta0 rho : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hmargin : A0 < A) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Icc 0 T, b ≤ beta0 - c * s) ∧
      ∀ initial : NonnegativePhaseDensity d, Measurable initial →
        (∀ z : PhasePoint d, initial z ≤ ENNReal.ofReal A0 *
          ENNReal.ofReal (Real.exp (-beta0 * ‖z.2‖ ^ 2))) →
        (∀ n : ℕ,
          Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossIterate initial n p.1 p.2) ∧
          (∀ z : PhasePoint d, physicalFrozenGainLossIterate initial n 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2)))) ∧
        (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
          Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
            |(physicalFrozenGainLossIterate initial (n+1) t z).toReal -
              (physicalFrozenGainLossIterate initial n t z).toReal| ≤ (2 * A) * rho ^ n) ∧
        ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
          CauchySeq (fun n : ℕ => (physicalFrozenGainLossIterate initial n t z).toReal) := by
  have hA : 0 ≤ A := hA0.trans hmargin.le
  obtain ⟨Tv, hTv, hbasev, hvalue⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_value_invariant
      (d := d) hb hc hbeta hA0 hmargin
  obtain ⟨Ts, hTs, hreserve, hcoeff⟩ := exists_pos_physicalGaussian_invariant_time
    (d := d) (B0 := 0) (B := 1) hb hc hbeta hA0 hmargin (by norm_num) (by norm_num) hrho0
  let T := min Tv Ts
  have hbase (s : ℝ) (hs : s ∈ Icc 0 T) : b ≤ beta0-c*s :=
    hbasev s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  refine ⟨T, lt_min hTv hTs, hbase, ?_⟩
  intro initial hi initialBound
  have hiter (n : ℕ) := hvalue initial hi initialBound n
  have hcap (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
        ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2)) :=
    (hiter n).2.2 t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ z
  have hreal (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      physicalFrozenGainLossIterate initial n t z ≠ ⊤ ∧
        Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
          (physicalFrozenGainLossIterate initial n t z).toReal ≤ A := by
    apply finite_and_weighted_real_le_of_gaussian hA
    simpa only [neg_mul] using hcap n t ht z
  have hgeom : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
      Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
        |(physicalFrozenGainLossIterate initial (n+1) t z).toReal -
          (physicalFrozenGainLossIterate initial n t z).toReal| ≤ (2 * A) * rho ^ n := by
    intro n
    induction n with
    | zero =>
        intro t ht z
        have hnonneg1 : 0 ≤ (physicalFrozenGainLossIterate initial (0+1) t z).toReal :=
          ENNReal.toReal_nonneg
        have hnonneg0 : 0 ≤ (physicalFrozenGainLossIterate initial 0 t z).toReal :=
          ENNReal.toReal_nonneg
        have hd : |(physicalFrozenGainLossIterate initial (0+1) t z).toReal -
            (physicalFrozenGainLossIterate initial 0 t z).toReal| ≤
              (physicalFrozenGainLossIterate initial (0+1) t z).toReal +
                (physicalFrozenGainLossIterate initial 0 t z).toReal :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        calc
          _ ≤ Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
              ((physicalFrozenGainLossIterate initial (0+1) t z).toReal +
                (physicalFrozenGainLossIterate initial 0 t z).toReal) :=
            mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
          _ ≤ A + A := by
            rw [mul_add]
            exact add_le_add (hreal 1 t ht z).2 (hreal 0 t ht z).2
          _ = _ := by rw [pow_zero, mul_one]; ring
    | succ n ih =>
        intro t ht z
        have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hDelta : 0 ≤ (2 * A) * rho ^ n := mul_nonneg (mul_nonneg (by norm_num) hA)
          (pow_nonneg hrho0.le n)
        have hdifference (s : ℝ) (hs : s ∈ Icc 0 t) (u : PhasePoint d) :
            |(physicalFrozenGainLossIterate initial (n+1) s u).toReal -
              (physicalFrozenGainLossIterate initial n s u).toReal| ≤
                ((2 * A) * rho ^ n) * Real.exp (-(beta0-c*s) * ‖u.2‖ ^ 2) := by
          simpa only [neg_mul] using gaussian_le_of_weighted_real_le (ih s (htime s hs) u)
        have hstep := physicalFrozenGainLossStep_weighted_difference_le_of_gaussian_schedule
          (initial := initial) (f := physicalFrozenGainLossIterate initial (n+1))
          (g := physicalFrozenGainLossIterate initial n) (beta := fun s => beta0-c*s)
          (A := A) (A0 := A0) (Delta := (2 * A) * rho ^ n) (b := b) (c := c) (t := t)
          (hiter (n+1)).1 (hiter n).1 ht.1 hb hc hA hA0 hDelta
          (fun s hs => hbase s (htime s hs)) (fun s _ => by ring_nf; exact le_rfl)
          (fun s hs => hcap (n+1) s (htime s hs))
          (fun s hs => hcap n s (htime s hs))
          (by simpa only [mul_zero, sub_zero] using initialBound) hdifference z
        have htheta := (hcoeff t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).2.2
        change _ ≤ ((2 * A) * rho ^ n) * _ at hstep
        change Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
          |(physicalFrozenGainLossIterate initial (n+1+1) t z).toReal -
            (physicalFrozenGainLossIterate initial (n+1) t z).toReal| ≤ _ at hstep
        calc
          _ ≤ _ := hstep
          _ ≤ ((2 * A) * rho ^ n) * rho := mul_le_mul_of_nonneg_left htheta.le hDelta
          _ = _ := by rw [pow_succ]; ring
  refine ⟨(fun n => ⟨(hiter n).1, (hiter n).2.1, hcap n⟩), hgeom, ?_⟩
  intro t ht z
  apply cauchySeq_of_le_geometric rho (2 * A) hrho1
  intro n
  rw [Real.dist_eq, abs_sub_comm]
  have hweight : 1 ≤ Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) :=
    Real.one_le_exp (mul_nonneg (hb.le.trans (hbase t ht)) (sq_nonneg _))
  exact (le_mul_of_one_le_left (abs_nonneg _) hweight).trans (hgeom n t ht z)

end

end Boltzmann.Kinetic
