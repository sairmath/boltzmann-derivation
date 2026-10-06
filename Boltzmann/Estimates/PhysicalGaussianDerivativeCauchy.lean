module

public import Boltzmann.Estimates.PhysicalGaussianDerivativeIterates
public import Boltzmann.Estimates.PhysicalGaussianIterateCauchy
public import Boltzmann.Estimates.PhysicalDerivativeStepDifference
public import Boltzmann.Estimates.PhysicalDerivativeContractionTime
public import Boltzmann.Estimates.ForcedGeometricEnvelope

/-!
# Genuine coupled derivative Cauchy bounds for the actual physical iterates

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the spatial differentiation following (A.10). The sequence is
the actual positive physical frozen iteration, not an assumed sequence
of differentiable approximations or an assumed contraction.

One positive horizon is chosen before initial data and all indices by
intersecting the proved derivative-invariant, density-geometric, and
exact numerical forcing horizons. They are not identified with each
other and no extra Gaussian reserve is spent at a successor.

The internal envelope is the actual natural recursion u(0)=2B and
u(n+1)=r*u(n)+2A*r^n. The density-error forcing is retained. Genuine
admitted iterate differentiability supplies the globally measurable
zero-extended canonical derivative field before the physical comparison
is applied. Its true output derivatives are identified by uniqueness.
The larger ratio sigma absorbs the forcing and gives a summable bound
for actual consecutive derivatives, hence an every-point Cauchy sequence.
No derivative continuity, differentiability of a limit or current density,
limit equation, or ordinary Bol-norm conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem gaussian_le_of_weighted_le
    {y C w : ℝ} (h : Real.exp w * y ≤ C) : y ≤ C * Real.exp (-w) := by
  calc
    y = (Real.exp w * y) * Real.exp (-w) := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

/-- ONE pre-data horizon retains every actual density/derivative invariant,
the density geometric rate, the forced derivative geometric rate, and a
genuine Cauchy sequence of the actual spatial derivatives at every point. -/
theorem exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_cauchy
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
        (∀ n : ℕ,
          Measurable (fun p : ℝ × PhasePoint d => physicalFrozenGainLossIterate initial n p.1 p.2) ∧
          (∀ z : PhasePoint d, physicalFrozenGainLossIterate initial n 0 z = initial z) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            physicalFrozenGainLossIterate initial n t z ≤ ENNReal.ofReal A *
              ENNReal.ofReal (Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2))) ∧
          (∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
            DifferentiableAt ℝ (fun x : Position d =>
              (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1 ∧
            ‖fderiv ℝ (fun x : Position d =>
              (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1‖ ≤
                B * Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2))) ∧
        (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
          Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
            |(physicalFrozenGainLossIterate initial (n+1) t z).toReal -
              (physicalFrozenGainLossIterate initial n t z).toReal| ≤ (2*A)*r^n) ∧
        (∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
          Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
            ‖fderiv ℝ (fun x : Position d =>
                (physicalFrozenGainLossIterate initial (n+1) t (x,z.2)).toReal) z.1 -
              fderiv ℝ (fun x : Position d =>
                (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1‖ ≤
              (2*B+2*A/(sigma-r))*sigma^n) ∧
        ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
          CauchySeq (fun n : ℕ => fderiv ℝ (fun x : Position d =>
            (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1) := by
  have hA : 0 ≤ A := hA0.trans hAmargin.le
  have hB : 0 ≤ B := hB0.trans hBmargin.le
  obtain ⟨Td, hTd, hbaseD, hderivatives⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_derivative_invariant
      (d := d) hb hc hbeta hA0 hAmargin hB0 hBmargin
  obtain ⟨Tv, hTv, _hbaseV, hvalues⟩ :=
    exists_pos_physicalFrozenGainLossIterate_gaussian_cauchy
      (d := d) (rho := r) hb hc hbeta hA0 hAmargin hr (hrs.trans hsigma)
  obtain ⟨Tc, hTc, _hreserve, hcoeff⟩ :=
    exists_pos_physicalGaussian_derivative_contraction_time
      (d := d) (rho := r) hb hc hbeta hA0 hAmargin hB0 hBmargin hr
  let T := min Td (min Tv Tc)
  have hsubD (s : ℝ) (hs : s ∈ Icc 0 T) : s ∈ Icc 0 Td :=
    ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hsubV (s : ℝ) (hs : s ∈ Icc 0 T) : s ∈ Icc 0 Tv :=
    ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsubC (s : ℝ) (hs : s ∈ Icc 0 T) : s ∈ Icc 0 Tc :=
    ⟨hs.1, hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hbase (s : ℝ) (hs : s ∈ Icc 0 T) : b ≤ beta0-c*s := hbaseD s (hsubD s hs)
  refine ⟨T, lt_min hTd (lt_min hTv hTc), hbase, ?_⟩
  intro initial hi initialBound initialDiff initialDerivativeBound
  have hiter (n : ℕ) := hderivatives initial hi initialBound initialDiff initialDerivativeBound n
  have hcap (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :=
    (hiter n).2.2.1 s (hsubD s hs) z
  have hdiff (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :=
    (hiter n).2.2.2 s (hsubD s hs) z
  have hgeomV (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :=
    (hvalues initial hi initialBound).2.1 n s (hsubV s hs) z
  let DF (n : ℕ) := intervalSpatialFDeriv T (physicalFrozenGainLossIterate initial n)
  have hDFm (n : ℕ) : Measurable (fun p : ℝ × PhasePoint d => DF n p.1 p.2) :=
    measurable_intervalSpatialFDeriv (hiter n).1 (fun s hs z => (hdiff n s hs z).1)
  have hDFspec (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :
      HasFDerivAt (fun x : Position d =>
        (physicalFrozenGainLossIterate initial n s (x,z.2)).toReal) (DF n s z) z.1 :=
    hasFDerivAt_intervalSpatialFDeriv hs z (hdiff n s hs z).1
  have hDFcap (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) (z : PhasePoint d) :
      ‖DF n s z‖ ≤ B * Real.exp (-(beta0-c*s) * ‖z.2‖ ^ 2) := by
    dsimp only [DF]
    rw [intervalSpatialFDeriv_eq_fderiv T _ hs z]
    exact (hdiff n s hs z).2
  let u : ℕ → ℝ := Nat.rec (2*B) (fun n un => r*un+(2*A)*r^n)
  have hu0 : u 0 = 2*B := rfl
  have hustep (n : ℕ) : u (n+1) = r*u n+(2*A)*r^n := rfl
  have hunonneg (n : ℕ) : 0 ≤ u n := by
    induction n with
    | zero => rw [hu0]; positivity
    | succ n ih => rw [hustep]; positivity
  have hubound : ∀ n : ℕ, u n ≤ (2*B+2*A/(sigma-r))*sigma^n := by
    simpa only [hu0] using le_geometric_of_forced_geometric_recurrence
      (u := u) hr.le hrs (by positivity : 0 ≤ 2*A) (hunonneg 0)
      (fun n => (hustep n).le)
  have hweightedCap (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :
      Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
        ‖fderiv ℝ (fun x : Position d =>
          (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1‖ ≤ B := by
    calc
      _ ≤ Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
          (B * Real.exp (-(beta0-c*t) * ‖z.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hdiff n t ht z).2 (Real.exp_nonneg _)
      _ = B := by
        rw [mul_left_comm, ← Real.exp_add]
        have hz : (beta0-c*t)*‖z.2‖^2 + -(beta0-c*t)*‖z.2‖^2 = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]
  have hforced : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z : PhasePoint d,
      Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
        ‖fderiv ℝ (fun x : Position d =>
            (physicalFrozenGainLossIterate initial (n+1) t (x,z.2)).toReal) z.1 -
          fderiv ℝ (fun x : Position d =>
            (physicalFrozenGainLossIterate initial n t (x,z.2)).toReal) z.1‖ ≤ u n := by
    intro n
    induction n with
    | zero =>
        intro t ht z
        calc
          _ ≤ Real.exp ((beta0-c*t) * ‖z.2‖ ^ 2) *
              (‖fderiv ℝ (fun x : Position d =>
                  (physicalFrozenGainLossIterate initial 1 t (x,z.2)).toReal) z.1‖ +
                ‖fderiv ℝ (fun x : Position d =>
                  (physicalFrozenGainLossIterate initial 0 t (x,z.2)).toReal) z.1‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_nonneg _)
          _ ≤ B+B := by
            rw [mul_add]
            exact add_le_add (hweightedCap 1 t ht z) (hweightedCap 0 t ht z)
          _ = u 0 := by rw [hu0]; ring
    | succ n ih =>
        intro t ht z
        have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hDelta : 0 ≤ (2*A)*r^n := by positivity
        have hdensity (s : ℝ) (hs : s ∈ Icc 0 t) (a : PhasePoint d) :
            |(physicalFrozenGainLossIterate initial (n+1) s a).toReal -
              (physicalFrozenGainLossIterate initial n s a).toReal| ≤
                ((2*A)*r^n)*Real.exp (-(beta0-c*s)*‖a.2‖^2) := by
          simpa only [neg_mul] using gaussian_le_of_weighted_le (hgeomV n s (htime s hs) a)
        have hderivative (s : ℝ) (hs : s ∈ Icc 0 t) (a : PhasePoint d) :
            ‖DF (n+1) s a-DF n s a‖ ≤ (u n)*Real.exp (-(beta0-c*s)*‖a.2‖^2) := by
          dsimp only [DF]
          rw [intervalSpatialFDeriv_eq_fderiv T _ (htime s hs) a,
            intervalSpatialFDeriv_eq_fderiv T _ (htime s hs) a]
          simpa only [neg_mul] using gaussian_le_of_weighted_le (ih s (htime s hs) a)
        obtain ⟨Rf, Rg, _hrealF, hactualF, _hrealG, hactualG, hstep⟩ :=
          exists_hasFDerivAt_physicalFrozenGainLossStep_difference_of_gaussian_schedule
            (d := d) (initial := initial) (f := physicalFrozenGainLossIterate initial (n+1))
            (g := physicalFrozenGainLossIterate initial n) (D := DF (n+1)) (E := DF n)
            (beta := fun s => beta0-c*s) (A := A) (B := B) (A0 := A0) (B0 := B0)
            (Delta := (2*A)*r^n) (Gamma := u n) (b := b) (c := c) (t := t)
            (hiter (n+1)).1 (hiter n).1 (hDFm (n+1)) (hDFm n)
            ht.1 hb hc hA hB hA0 hB0 hDelta (hunonneg n)
            (fun s hs => hbase s (htime s hs)) (fun s _ => by ring_nf; exact le_rfl)
            (fun s hs => hcap (n+1) s (htime s hs))
            (fun s hs => hcap n s (htime s hs))
            (fun s hs => hDFspec (n+1) s (htime s hs))
            (fun s hs => hDFspec n s (htime s hs))
            (fun s hs => hDFcap (n+1) s (htime s hs))
            (fun s hs => hDFcap n s (htime s hs)) hdensity hderivative
            (by simpa only [mul_zero, sub_zero] using initialBound) z.1 z.2
            (initialDiff (z.1+(-t)•z.2,z.2)).hasFDerivAt
            (by simpa only [mul_zero, sub_zero] using
              initialDerivativeBound (z.1+(-t)•z.2,z.2))
        change HasFDerivAt (fun x : Position d =>
          (physicalFrozenGainLossIterate initial (n+1+1) t (x,z.2)).toReal) Rf z.1 at hactualF
        change HasFDerivAt (fun x : Position d =>
          (physicalFrozenGainLossIterate initial (n+1) t (x,z.2)).toReal) Rg z.1 at hactualG
        rw [hactualF.fderiv, hactualG.fderiv]
        have htheta := (hcoeff t (hsubC t ht)).2.2.1
        have hpsi := (hcoeff t (hsubC t ht)).2.2.2
        calc
          _ ≤ _ := hstep
          _ ≤ (u n)*r + ((2*A)*r^n)*1 := add_le_add
            (mul_le_mul_of_nonneg_left htheta.le (hunonneg n))
            (mul_le_mul_of_nonneg_left hpsi hDelta)
          _ = u (n+1) := by rw [hustep]; ring
  have hgeomD (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint d) :=
    (hforced n t ht z).trans (hubound n)
  refine ⟨(fun n => ⟨(hiter n).1, (hiter n).2.1, hcap n, hdiff n⟩), hgeomV, hgeomD, ?_⟩
  intro t ht z
  apply cauchySeq_of_le_geometric sigma (2*B+2*A/(sigma-r)) hsigma
  intro n
  rw [dist_eq_norm, norm_sub_rev]
  have hweight : 1 ≤ Real.exp ((beta0-c*t)*‖z.2‖^2) :=
    Real.one_le_exp (mul_nonneg (hb.le.trans (hbase t ht)) (sq_nonneg _))
  exact (le_mul_of_one_le_left (norm_nonneg _) hweight).trans (hgeomD n t ht z)

end

end Boltzmann.Kinetic
