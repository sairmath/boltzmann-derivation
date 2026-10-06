module

public import Boltzmann.Main.TheoremOneDecreasingWeight
public import Boltzmann.Estimates.AECollisionOperatorLocalization

/-!
# Actual Theorem-1 collision localization with the explicit decreasing weight

Source: complete locked arXiv:2408.07818v3 printed pages 5--7 and 188--189,
the equation-(1.16) essential bound at `2 * beta`, the interval solution of
(1.13), and the characteristic collision estimate (A.7)--(A.10).

The actual repaired target's density and finite interval solution are used
without replacement. At `0 ≤ s < t ≤ T`, the explicit weight schedule
supplies the positive decay rate `beta / (T + 1)`, both weight comparisons,
and the exact two-time decrease. The admitted solution supplies slice
measurability and the actual collision-finiteness certificate at time `s`.
There is no extra partner bound, collision-finiteness or regularity premise.

The conclusion remains an AE-phase bound for each fixed lattice center,
with the literal local Euclidean ball inside the event. The covering
premise is explicit. The single factor `A`, factor two for gain plus loss,
full-sphere Gaussian coefficient and actual dyadic neighborhood sum remain
unchanged. No density propagation, pointwise upgrade or full (A.5) is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T beta A : ℝ} {f : TimeDependentDensity d}

/-- The actual repaired Theorem-1 inputs discharge every analytic premise
of the positive-gap AE collision localizer, with the prescribed schedule. -/
theorem theoremOneClassical_ae_weighted_collisionOperator_characteristic_le_dyadic
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (k : Fin d → ℤ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        maxwellianWeight (theoremOneDecreasingWeight beta T t) z *
          ENNReal.ofReal |collisionOperator (f s) (z.1 - (t - s) • z.2) z.2
            (solution.equation.collision_finite s ⟨hs, hst.le.trans ht⟩
              (z.1 - (t - s) • z.2, z.2))| ≤
          2 * collisionLocalizationMass beta d * ENNReal.ofReal A *
            ENNReal.ofReal ((2 / Real.sqrt ((beta / (T + 1)) * (t - s))) *
              Real.exp ((beta / (T + 1)) / (8 * T))) *
                ∑' n : ℕ, ENNReal.ofReal
                  (Real.exp (-((beta / (T + 1)) / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                  ∑' j : {j : Fin d → ℤ //
                    ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                    bolLocalSup (theoremOneDecreasingWeight beta T s) (f s) j.1 := by
  have hsIcc : s ∈ Set.Icc 0 T := ⟨hs, hst.le.trans ht⟩
  have htIcc : t ∈ Set.Icc 0 T := ⟨hs.trans hst.le, ht⟩
  have properties := theoremOneDecreasingWeight_properties hbeta hT
  have hr : 0 < t - s := sub_pos.mpr hst
  have hrT : t - s ≤ T := by linarith
  have hbetaBase : beta ≤ theoremOneDecreasingWeight beta T t :=
    (properties.2.2.1 t htIcc).1
  have hdecay : theoremOneDecreasingWeight beta T t -
      theoremOneDecreasingWeight beta T s ≤ -((beta / (T + 1)) * (t - s)) := by
    rw [properties.2.2.2.2 s t]
    exact le_of_eq (by ring)
  have hbound := theoremOneDecreasingWeight_essSup hbeta hT bound hsIcc
  filter_upwards
    [ae_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_shift_le_dyadic_of_essSup
      hcover properties.1 hr hrT hbetaBase hdecay
      (solution.measurable_on_interval s hsIcc) hbound k] with z hz
  intro hx
  exact hz hx (solution.equation.collision_finite s hsIcc
    (z.1 - (t - s) • z.2, z.2))

end

end Boltzmann.Main
