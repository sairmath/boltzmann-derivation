module

public import Boltzmann.Main.TheoremOneDecreasingWeight
public import Boltzmann.Estimates.FixedVelocityCollisionOperatorLocalization
public import Boltzmann.Estimates.BolLocalSupSpatialBridge

/-!
# Actual Theorem-1 collision localization at every fixed incoming velocity

Source: complete locked arXiv:2408.07818v3 printed pages 5--7 and 188--189,
the source essential bound at `2 * beta`, interval equation (1.13), and
the characteristic collision estimate (A.7)--(A.10). The original density,
explicit decreasing weight and actual shifted collision-finiteness
certificate are retained. The source inputs discharge the rate, positive
gap, weight ordering and essential-bound premises.

Every incoming velocity is fixed before the AE-position event; no
uncountable intersection or AE-phase restriction to a velocity fiber is
used. The principal theorem has no spatial or velocity regularity input.
The exact one-factor A, factor two, full-sphere Gaussian coefficient and
literal dyadic neighborhood sum are unchanged.

A separate OPTIONAL ordinary local-supremum consumer assumes explicit
spatial lower semicontinuity of the actual weighted absolute collision
operator at every fixed velocity. This assumption is not inferred from
the source solution or added to its predicate. No velocity regularity,
evolved-density propagation or full (A.5) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.Estimates MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T beta A : ℝ} {f : TimeDependentDensity d}

/-- The actual repaired source inputs give the weighted collision bound
for EVERY fixed incoming velocity and AE position, without new regularity. -/
theorem theoremOneClassical_forall_velocity_ae_position_weighted_collisionOperator_characteristic_le_dyadic
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        maxwellianWeight (theoremOneDecreasingWeight beta T t) (x, v) *
          ENNReal.ofReal |collisionOperator (f s) (x - (t - s) • v) v
            (solution.equation.collision_finite s ⟨hs, hst.le.trans ht⟩
              (x - (t - s) • v, v))| ≤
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
    [forall_velocity_ae_position_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_le_dyadic_of_essSup
      hcover properties.1 hr hrT hbetaBase hdecay hbound k v] with x hx
  intro hcell
  exact hx hcell (solution.equation.collision_finite s hsIcc (x - (t - s) • v, v))

/-- An OPTIONAL spatial-regularity bridge turns the genuine every-velocity
AE-position estimate into the original ordinary closed-cell supremum.
Lower semicontinuity of this actual weighted operator is explicitly assumed. -/
theorem theoremOneClassical_bolLocalSup_collisionOperator_characteristic_le_dyadic_of_spatial_lowerSemicontinuousOn
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hcover : LatticeBallsCover d) (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (k : Fin d → ℤ)
    (hreg : ∀ v : Boltzmann.Velocity d, LowerSemicontinuousOn
      (fun x : Boltzmann.Position d ↦
        maxwellianWeight (theoremOneDecreasingWeight beta T t) (x, v) *
          ENNReal.ofReal |collisionOperator (f s) (x - (t - s) • v) v
            (solution.equation.collision_finite s ⟨hs, hst.le.trans ht⟩
              (x - (t - s) • v, v))|)
      {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) :
    bolLocalSup (theoremOneDecreasingWeight beta T t)
      (fun z : Boltzmann.PhasePoint d ↦
        ENNReal.ofReal |collisionOperator (f s) (z.1 - (t - s) • z.2) z.2
          (solution.equation.collision_finite s ⟨hs, hst.le.trans ht⟩
            (z.1 - (t - s) • z.2, z.2))|) k ≤
        2 * collisionLocalizationMass beta d * ENNReal.ofReal A *
          ENNReal.ofReal ((2 / Real.sqrt ((beta / (T + 1)) * (t - s))) *
            Real.exp ((beta / (T + 1)) / (8 * T))) *
              ∑' n : ℕ, ENNReal.ofReal
                (Real.exp (-((beta / (T + 1)) / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                ∑' j : {j : Fin d → ℤ //
                  ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                  bolLocalSup (theoremOneDecreasingWeight beta T s) (f s) j.1 := by
  apply bolLocalSup_le_of_forall_velocity_ae_position_le
    (theoremOneDecreasingWeight beta T t)
    (fun z : Boltzmann.PhasePoint d ↦
      ENNReal.ofReal |collisionOperator (f s) (z.1 - (t - s) • z.2) z.2
        (solution.equation.collision_finite s ⟨hs, hst.le.trans ht⟩
          (z.1 - (t - s) • z.2, z.2))|) k _ hreg
  intro v
  have hae :=
    theoremOneClassical_forall_velocity_ae_position_weighted_collisionOperator_characteristic_le_dyadic
      f₀ solution hcover hbeta hT bound hs hst ht k v
  have hclosed : MeasurableSet
      {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} :=
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const).measurableSet
  filter_upwards [ae_restrict_of_ae hae,
    ae_restrict_mem (μ := (volume : Measure (Boltzmann.Position d))) hclosed] with x hx hcell
  exact hx hcell

end

end Boltzmann.Main
