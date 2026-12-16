module

public import Boltzmann.Estimates.PhysicalFrozenGainLossGaussianDerivativeBound
public import Boltzmann.Estimates.PhysicalFrozenGainLossIterates
public import Boltzmann.Estimates.IntervalSpatialDerivativeMeasurable
public import Boltzmann.Estimates.PhysicalGaussianInvariantTime

/-!
# Genuine Gaussian spatial derivatives of every actual frozen iterate

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual equation (1.13), characteristic formula (A.6), and
spatial differentiation following (A.10). This is an invariant for the
specified natural iteration, not a convergence or solution theorem.

One positive horizon is chosen before the initial datum and index, as the
minimum of the proved value horizon and the numerical derivative horizon.
Every index retains the same linear weight beta0-c*t. The seed derivative
is the genuine initial derivative composed with spatial translation, with
no initial derivative continuity. At a successor the preceding iterate's
proved admitted differentiability supplies its actual canonical derivative;
the measured zero extension allows the physical one-step derivative theorem
to be applied without any outside-time differentiability assumption.

The resulting bound is on the true spatial Frechet derivative at EVERY
admitted time and point. No assumed derivative invariant, differentiability
of the existing representative, ordinary Bol norm, Cauchy convergence, or
limit equation is used or claimed. The original positive kernel and full
sphere remain in the physical step, and no new reserve is spent per index.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Every actual iterate has genuine everywhere spatial derivatives with
one uniform Gaussian bound, together with its existing density invariant,
joint measurability, and exact SAME initial value. The common positive
horizon is selected before the initial datum or iteration index. -/
theorem exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_invariant
    {A0 A B0 B b c beta0 : ℝ} (hb : 0 < b) (hc : 0 < c) (hbeta : b < beta0)
    (hA0 : 0 ≤ A0) (hAmargin : A0 < A) (hB0 : 0 ≤ B0) (hBmargin : B0 < B) :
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
        ∀ n : ℕ,
          Measurable (fun p : ℝ × PhasePoint d =>
            physicalFrozenGainLossIterate initial n p.1 p.2) ∧
          (∀ z : PhasePoint d, physicalFrozenGainLossIterate initial n 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2))) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            DifferentiableAt ℝ (fun x : Position d =>
              (physicalFrozenGainLossIterate initial n t (x, z.2)).toReal) z.1 ∧
            ‖fderiv ℝ (fun x : Position d =>
              (physicalFrozenGainLossIterate initial n t (x, z.2)).toReal) z.1‖ ≤
                B * Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2)) := by
  obtain ⟨Tv, hTv, hbaseV, hvalues⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_value_invariant
      (d := d) hb hc hbeta hA0 hAmargin
  obtain ⟨Td, hTd, _hbaseD, hcoeff⟩ :=
    exists_pos_physicalGaussian_invariant_time (d := d) (rho := 1)
      hb hc hbeta hA0 hAmargin hB0 hBmargin zero_lt_one
  let T := min Tv Td
  have hsubV (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc 0 Tv :=
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have hsubD (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ Icc 0 Td :=
    ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hbase (s : ℝ) (hs : s ∈ Icc 0 T) : b ≤ beta0 - c * s :=
    hbaseV s (hsubV s hs)
  refine ⟨T, lt_min hTv hTd, hbase, ?_⟩
  intro initial hi initialBound initialDiff initialDerivativeBound
  have hvall := hvalues initial hi initialBound
  have hA : 0 ≤ A := hA0.trans hAmargin.le
  have hB : 0 ≤ B := hB0.trans hBmargin.le
  have hdall : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
      DifferentiableAt ℝ (fun x : Position d =>
        (physicalFrozenGainLossIterate initial n t (x, z.2)).toReal) z.1 ∧
      ‖fderiv ℝ (fun x : Position d =>
        (physicalFrozenGainLossIterate initial n t (x, z.2)).toReal) z.1‖ ≤
          B * Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2) := by
    intro n
    induction n with
    | zero =>
        intro t ht z
        have hseed : HasFDerivAt (fun x : Position d =>
            (physicalFrozenGainLossIterate initial 0 t (x, z.2)).toReal)
            (fderiv ℝ (fun x : Position d => (initial (x, z.2)).toReal)
              (z.1 + (-t) • z.2)) z.1 := by
          change HasFDerivAt (fun x : Position d =>
            (initial (x + (-t) • z.2, z.2)).toReal) _ z.1
          exact (hasFDerivAt_comp_add_right _).2
            (initialDiff (z.1 + (-t) • z.2, z.2)).hasFDerivAt
        refine ⟨hseed.differentiableAt, ?_⟩
        rw [hseed.fderiv]
        refine (initialDerivativeBound (z.1 + (-t) • z.2, z.2)).trans ?_
        apply mul_le_mul (hBmargin.le) _ (Real.exp_nonneg _) hB
        apply Real.exp_le_exp.mpr
        have hct : 0 ≤ c * t := mul_nonneg hc.le ht.1
        nlinarith [sq_nonneg ‖z.2‖]
    | succ n ih =>
        let D := intervalSpatialFDeriv T (physicalFrozenGainLossIterate initial n)
        have hDmeas : Measurable (fun p : ℝ × PhasePoint d => D p.1 p.2) :=
          measurable_intervalSpatialFDeriv (hvall n).1 (fun s hs z => (ih s hs z).1)
        intro t ht z
        have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T :=
          ⟨hs.1, hs.2.trans ht.2⟩
        have hD (s : ℝ) (hs : s ∈ Icc 0 t) (a : PhasePoint d) :
            HasFDerivAt (fun x : Position d =>
              (physicalFrozenGainLossIterate initial n s (x, a.2)).toReal)
                (D s a) a.1 :=
          hasFDerivAt_intervalSpatialFDeriv (htime s hs) a (ih s (htime s hs) a).1
        have hDcap (s : ℝ) (hs : s ∈ Icc 0 t) (a : PhasePoint d) :
            ‖D s a‖ ≤ B * Real.exp (-(beta0 - c * s) * ‖a.2‖ ^ 2) := by
          dsimp only [D]
          rw [intervalSpatialFDeriv_eq_fderiv T _ (htime s hs) a]
          exact (ih s (htime s hs) a).2
        obtain ⟨R, _hreal, hactual, hweighted⟩ :=
          exists_hasFDerivAt_physicalFrozenGainLossStep_gaussian_bound_of_schedule
            (d := d) (initial := initial) (f := physicalFrozenGainLossIterate initial n)
            (D := D) (beta := fun s => beta0 - c * s)
            (A := A) (B := B) (A0 := A0) (B0 := B0) (b := b) (c := c) (t := t)
            (hvall n).1 hDmeas ht.1 hb hc hA hB hA0 hB0
            (fun s hs => hbase s (htime s hs))
            (fun s _ => by ring_nf; exact le_rfl)
            (fun s hs a => (hvall n).2.2 s (hsubV s (htime s hs)) a)
            hD hDcap (by simpa only [mul_zero, sub_zero] using initialBound)
            z.1 z.2 (initialDiff (z.1 + (-t) • z.2, z.2)).hasFDerivAt
            (by simpa only [mul_zero, sub_zero] using
              initialDerivativeBound (z.1 + (-t) • z.2, z.2))
        have hweightedB : Real.exp ((beta0 - c * t) * ‖z.2‖ ^ 2) * ‖R‖ ≤ B :=
          hweighted.trans (hcoeff t (hsubD t ht)).2.1
        have hRbound : ‖R‖ ≤ B * Real.exp (-(beta0 - c * t) * ‖z.2‖ ^ 2) := by
          have hdiv := (le_div_iff₀ (Real.exp_pos ((beta0 - c * t) * ‖z.2‖ ^ 2))).2
            (by simpa only [mul_comm] using hweightedB)
          simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using hdiv
        change HasFDerivAt (fun x : Position d =>
          (physicalFrozenGainLossIterate initial (n + 1) t (x, z.2)).toReal) R z.1 at hactual
        exact ⟨hactual.differentiableAt, hactual.fderiv.symm ▸ hRbound⟩
  intro n
  exact ⟨(hvall n).1, (hvall n).2.1,
    (fun t ht z => (hvall n).2.2 t (hsubV t ht) z), hdall n⟩

end

end Boltzmann.Kinetic
