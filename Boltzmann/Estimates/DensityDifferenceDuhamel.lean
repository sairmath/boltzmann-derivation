module

public import Boltzmann.Estimates.DyadicCollisionDensityDifference
public import Boltzmann.Kinetic.IntervalDuhamel

/-!
# The actual Duhamel difference of two specified mild densities

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.13), formula (A.6) and localization (A.7)--(A.10).
Both densities and their separate initial values remain literal.
Their genuine time integrabilities precede subtraction. The four-term
physical collision difference is localized only at strictly positive
time gaps, with the actual null diagonal removed by restricted-measure
equality. No comparison norm, time measurability of a supremum, or
desired difference inequality is assumed. The original full sphere,
closed unit cells and exact dyadic radii are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The genuine neighboring-cell majorant of the specified two-density
difference, with the same four-term coefficient as spatial increments. -/
def densityDifferenceDuhamelDyadicMajorant {d : ℕ}
    (eta : ℝ → ℝ) (f g : TimeDependentDensity d) (betaBase c T t : ℝ)
    (C : ℝ≥0∞) (k : Fin d → ℤ) (s : ℝ) : ℝ≥0∞ :=
  4 * collisionLocalizationMass betaBase d * C *
    ENNReal.ofReal ((2 / Real.sqrt (c * (t - s))) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup (eta s)
            (fun z : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal |(f s z).toReal - (g s z).toReal|) j.1

end

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initialF initialG : NonnegativePhaseDensity d}
  {f g : TimeDependentDensity d}

/-- Subtract both actual mild formulas only after obtaining both genuine
time integrabilities; their initial densities need not be equal. -/
theorem IntervalMildBoltzmannSolution.densityDifference_duhamel
    (solutionF : IntervalMildBoltzmannSolution T initialF f)
    (solutionG : IntervalMildBoltzmannSolution T initialG g)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
    IntervalIntegrable
        (intervalDuhamelIntegrand T f solutionF.collision_finite t z) volume 0 t ∧
    IntervalIntegrable
        (intervalDuhamelIntegrand T g solutionG.collision_finite t z) volume 0 t ∧
    IntervalIntegrable (fun s ↦
      intervalDuhamelIntegrand T f solutionF.collision_finite t z s -
        intervalDuhamelIntegrand T g solutionG.collision_finite t z s) volume 0 t ∧
    (f t z).toReal - (g t z).toReal =
      (initialF (z.1 - t • z.2, z.2)).toReal -
        (initialG (z.1 - t • z.2, z.2)).toReal +
        ∫ s in (0 : ℝ)..t,
          intervalDuhamelIntegrand T f solutionF.collision_finite t z s -
            intervalDuhamelIntegrand T g solutionG.collision_finite t z s := by
  have hF := solutionF.integrand_intervalIntegrable t ht z
  have hG := solutionG.integrand_intervalIntegrable t ht z
  refine ⟨hF, hG, hF.sub hG, ?_⟩
  have formulaF := solutionF.duhamel t ht z
  have formulaG := solutionG.duhamel t ht z
  rw [intervalIntegral.integral_sub hF hG]
  simp only [transportDensity_apply, freeTransport, neg_smul, ← sub_eq_add_neg] at formulaF formulaG
  rw [formulaF, formulaG]
  ring

/-- The literal local norm of two solutions' actual difference obeys
the derived dyadic Duhamel bound, including the transported initial
difference. No finite desired norm or time-majorant premise is used. -/
theorem IntervalMildBoltzmannSolution.bolLocalSup_densityDifference_le_dyadic
    (solutionF : IntervalMildBoltzmannSolution T initialF f)
    (solutionG : IntervalMildBoltzmannSolution T initialG g)
    {eta : ℝ → ℝ} {betaBase c : ℝ} {C : ℝ≥0∞}
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hg : ∀ s ∈ paperSolutionTimeInterval T, Measurable (g s))
    (hcover : LatticeBallsCover d) (hc : 0 < c)
    (sourceF : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (sourceG : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      g s z ≤ C * ENNReal.ofReal (Real.exp (-eta s * ‖z.2‖ ^ 2)))
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) (hbase : betaBase ≤ eta t)
    (hdecay : ∀ s ∈ Ioo 0 t, eta t - eta s ≤ -(c * (t - s)))
    (k : Fin d → ℤ) :
    bolLocalSup (eta t)
        (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |(f t z).toReal - (g t z).toReal|) k ≤
      bolLocalSup (eta t) (transportDensity t
        (fun z : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |(initialF z).toReal - (initialG z).toReal|)) k +
      ∫⁻ s in Ioc 0 t, densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s := by
  apply iSup_le
  rintro ⟨z, hz⟩
  obtain ⟨_, _, _hL1, heq⟩ := solutionF.densityDifference_duhamel solutionG t ht z
  let H : ℝ → ℝ := fun s ↦
    intervalDuhamelIntegrand T f solutionF.collision_finite t z s -
      intervalDuhamelIntegrand T g solutionG.collision_finite t z s
  have hintegral : ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s| ≤
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal |H s| := by
    rw [intervalIntegral.integral_of_le ht.1]
    simpa only [Real.enorm_eq_ofReal_abs] using
      enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc 0 t)) H
  have hfree : maxwellianWeight (eta t) z *
      ENNReal.ofReal |(initialF (z.1 - t • z.2, z.2)).toReal -
        (initialG (z.1 - t • z.2, z.2)).toReal| ≤
        bolLocalSup (eta t) (transportDensity t
          (fun a : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |(initialF a).toReal - (initialG a).toReal|)) k := by
    have hpoint := le_iSup (fun a : {a : Boltzmann.PhasePoint d //
      ‖a.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦ bolIntegrand (eta t) (transportDensity t
        (fun a : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |(initialF a).toReal - (initialG a).toReal|)) a.1)
      ⟨z, hz⟩
    simpa only [bolLocalSup, bolIntegrand, transportDensity_apply, freeTransport,
      neg_smul, ← sub_eq_add_neg] using hpoint
  have hlocal : (∫⁻ s in Ioc 0 t, maxwellianWeight (eta t) z * ENNReal.ofReal |H s|) ≤
      ∫⁻ s in Ioc 0 t, densityDifferenceDuhamelDyadicMajorant eta f g betaBase c T t C k s := by
    apply lintegral_mono_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hsT : s ∈ paperSolutionTimeInterval T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hr : 0 < t - s := sub_pos.mpr hs.2
    have hrT : t - s ≤ T := (sub_le_self t hs.1.le).trans ht.2
    have hphysical : H s =
        collisionOperator (f s) (z.1 - (t - s) • z.2) z.2
          (solutionF.collision_finite s hsT (z.1 - (t - s) • z.2, z.2)) -
        collisionOperator (g s) (z.1 - (t - s) • z.2) z.2
          (solutionG.collision_finite s hsT (z.1 - (t - s) • z.2, z.2)) := by
      dsimp only [H]
      rw [intervalDuhamelIntegrand_of_mem_eq_gain_sub_loss T f solutionF.collision_finite t z s hsT,
        intervalDuhamelIntegrand_of_mem_eq_gain_sub_loss T g solutionG.collision_finite t z s hsT]
      rfl
    rw [hphysical]
    exact maxwellianWeight_mul_abs_collisionOperator_sub_characteristic_le_dyadic_of_pointwise_gaussian
      hcover hc hr hrT hbase (hdecay s hs) (hf s hsT) (hg s hsT)
      (sourceF s hsT) (sourceG s hsT) k z.1 z.2 hz
      (solutionF.collision_finite s hsT (z.1 - (t - s) • z.2, z.2))
      (solutionG.collision_finite s hsT (z.1 - (t - s) • z.2, z.2))
  have habs : ENNReal.ofReal |(f t z).toReal - (g t z).toReal| ≤
      ENNReal.ofReal |(initialF (z.1 - t • z.2, z.2)).toReal -
        (initialG (z.1 - t • z.2, z.2)).toReal| +
        ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s| := by
    rw [heq]
    exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq
      (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))
  calc
    _ ≤ maxwellianWeight (eta t) z *
        (ENNReal.ofReal |(initialF (z.1 - t • z.2, z.2)).toReal -
          (initialG (z.1 - t • z.2, z.2)).toReal| +
          ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s|) := mul_le_mul' le_rfl habs
    _ = maxwellianWeight (eta t) z *
        ENNReal.ofReal |(initialF (z.1 - t • z.2, z.2)).toReal -
          (initialG (z.1 - t • z.2, z.2)).toReal| +
          maxwellianWeight (eta t) z * ENNReal.ofReal |∫ s in (0 : ℝ)..t, H s| := mul_add _ _ _
    _ ≤ _ + maxwellianWeight (eta t) z * (∫⁻ s in Ioc 0 t, ENNReal.ofReal |H s|) :=
      add_le_add hfree (mul_le_mul' le_rfl hintegral)
    _ = _ + ∫⁻ s in Ioc 0 t, maxwellianWeight (eta t) z * ENNReal.ofReal |H s| := by
      congr 1
      exact (lintegral_const_mul' (maxwellianWeight (eta t) z) _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := add_le_add le_rfl hlocal

end

end Boltzmann.Kinetic
