module

public import Boltzmann.Estimates.FreeTransportGaussianShell
public import Boltzmann.Estimates.BolLocalizationShift
public import Boltzmann.Estimates.BolLocalizationDyadicSum

/-!
# Genuine pointwise free-transport localization in a decreasing weight

Source: complete locked arXiv:2408.07818v3 Appendix A, printed pages
188--189, the free-transport term in (A.6) and its Bol-norm bound after
(A.10). The original function is evaluated at the exact free-transport
shift; no AE representative or additional phase regularity is used.

The explicit Euclidean radius-sqrt(d) cover, positive time gap and weight
decrease are retained. Actual dyadic displacement coverage, its Gaussian
tail and the genuine lattice multiplicity yield a pointwise local bound
and an ordinary Bol-norm bound. They allow infinite initial values/norms
and require neither a Maxwellian essential bound nor collision estimates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem bolIntegrand_freeTransport_eq_weightDifference
    (betaTime betaInitial r : ℝ) (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    bolIntegrand betaTime (fun z ↦ f (freeTransport (-r) z)) (x, v) =
      ENNReal.ofReal (Real.exp ((betaTime - betaInitial) * ‖v‖ ^ 2)) *
        bolIntegrand betaInitial f (x - r • v, v) := by
  simp only [bolIntegrand, maxwellianWeight, freeTransport, neg_smul, ← sub_eq_add_neg]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hexponent : betaTime * ‖v‖ ^ 2 =
      (betaTime - betaInitial) * ‖v‖ ^ 2 + betaInitial * ‖v‖ ^ 2 := by ring
  rw [hexponent]

/-- The free-transport term is bounded at EVERY point in the original cell.
Its small-time displacement is selected by actual dyadic coverage. -/
theorem bolIntegrand_freeTransport_le_dyadic
    (hcover : LatticeBallsCover d) {betaTime betaInitial c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hdecay : betaTime - betaInitial ≤ -(c * r))
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)) :
    bolIntegrand betaTime (fun z ↦ f (freeTransport (-r) z)) (x, v) ≤
      ENNReal.ofReal (Real.exp (c / (8 * T))) *
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
            bolLocalSup betaInitial f j.1 := by
  obtain ⟨n, hshift, hgaussian⟩ :=
    exists_freeTransport_dyadic_displacement_gaussian_shell hc hr hrT v
  let W : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ m) ^ 2))
  let N : ℕ → ℝ≥0∞ := fun m ↦
    ∑' j : {j : Fin d → ℤ //
      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ m + 2 * ((d : ℝ) + 1)},
      bolLocalSup betaInitial f j.1
  have hlocal : bolIntegrand betaInitial f (x - r • v, v) ≤ N n :=
    bolIntegrand_characteristic_shift_le_tsum_bolLocalSup hcover f k x v v hx hshift
  have hweight :
      ENNReal.ofReal (Real.exp ((betaTime - betaInitial) * ‖v‖ ^ 2)) ≤
        ENNReal.ofReal (Real.exp (c / (8 * T))) * W n := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(c * r) * ‖v‖ ^ 2)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hdecay (sq_nonneg _)))
      _ ≤ ENNReal.ofReal (Real.exp (c / (8 * T)) *
          Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hgaussian
      _ = _ := ENNReal.ofReal_mul (Real.exp_nonneg _)
  rw [bolIntegrand_freeTransport_eq_weightDifference]
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (c / (8 * T))) * W n) * N n :=
      mul_le_mul' hweight hlocal
    _ = ENNReal.ofReal (Real.exp (c / (8 * T))) * (W n * N n) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (c / (8 * T))) * ∑' m : ℕ, W m * N m :=
      mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun m : ℕ ↦ W m * N m) n)
    _ = _ := rfl

/-- Actual ordinary Bol-norm control of the free-transport term, not an
essential-norm bound. No initial finiteness or regularity premise is needed. -/
theorem bolNorm_freeTransport_le
    (hcover : LatticeBallsCover d) {betaTime betaInitial c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hdecay : betaTime - betaInitial ≤ -(c * r))
    (f : NonnegativePhaseDensity d) :
    bolNorm betaTime (fun z ↦ f (freeTransport (-r) z)) ≤
      (ENNReal.ofReal (Real.exp (c / (8 * T))) *
        dyadicBolLocalizationCoefficient (c / (8 * T)) d) * bolNorm betaInitial f := by
  have hlocal (k : Fin d → ℤ) :
      bolLocalSup betaTime (fun z ↦ f (freeTransport (-r) z)) k ≤
        ENNReal.ofReal (Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaInitial f j.1 := by
    apply iSup_le
    intro z
    exact bolIntegrand_freeTransport_le_dyadic
      hcover hc hr hrT hdecay f k z.1.1 z.1.2 z.2
  have hsum :
      (∑' k : Fin d → ℤ, ∑' n : ℕ,
        ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
            bolLocalSup betaInitial f j.1) ≤
        dyadicBolLocalizationCoefficient (c / (8 * T)) d * bolNorm betaInitial f := by
    rw [ENNReal.tsum_comm]
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_dyadic_neighborhood_bolLocalSup_le (c / (8 * T)) betaInitial f
  calc
    _ ≤ ∑' k : Fin d → ℤ, ENNReal.ofReal (Real.exp (c / (8 * T))) *
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
            bolLocalSup betaInitial f j.1 := ENNReal.tsum_le_tsum hlocal
    _ = ENNReal.ofReal (Real.exp (c / (8 * T))) *
        (∑' k : Fin d → ℤ, ∑' n : ℕ,
          ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaInitial f j.1) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (c / (8 * T))) *
        (dyadicBolLocalizationCoefficient (c / (8 * T)) d * bolNorm betaInitial f) :=
      mul_le_mul' le_rfl hsum
    _ = _ := (mul_assoc _ _ _).symm

/-- The actual free-transport coefficient is finite under its physical
positive-gap hypotheses, independently of any evolving norm. -/
theorem freeTransport_bolNorm_coefficient_ne_top
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ENNReal.ofReal (Real.exp (c / (8 * T))) *
      dyadicBolLocalizationCoefficient (c / (8 * T)) d ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (dyadicBolLocalizationCoefficient_ne_top (div_pos hc (by positivity)) d)

end

end Boltzmann.Estimates
