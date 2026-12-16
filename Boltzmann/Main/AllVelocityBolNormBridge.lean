module

public import Boltzmann.Estimates.BolLocalSupSpatialBridge
public import Boltzmann.Main.SpatialEssentialDensityBound

/-!
# Ordinary Bol norm of an all-velocity spatial representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the exact norm (1.15) and the local supremum step
after (A.10). The original closed unit cells and every velocity are kept.

For each fixed velocity separately, the representative is spatially
continuous and spatial-AE equal to the original density. The existing
closed-cell support argument, including its boundary and dimension-zero
cases, identifies its ordinary local supremum with its spatial essential
supremum. Actual AE equality is restricted to that cell before transfer
to the original density. The lattice sum equality is extended and needs
no finite norm, joint measurability, or velocity regularity.

The actual-source consumer uses the proved original all-velocity
spatial-essential density bound. Existence and spatial continuity of a
representative are NOT asserted here; the exact representation fields
remain explicit. In particular, mere phase-AE equality would not suffice,
and the ordinary norm of the original exceptional point values is not
identified with that of the representative. No gradient propagation,
complete (A.5), or Theorem 1 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The ordinary local supremum of a spatially continuous representative
equals the original density's all-velocity spatial-essential cell value.
The AE event may depend on velocity; no common event is taken. -/
theorem bolLocalSup_eq_iSup_essSup_position_of_continuous_representative
    {d : ℕ} (beta : ℝ) (f q : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (hcontinuous : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d => q (x, v)))
    (hequal : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      q (x, v) = f (x, v)) :
    bolLocalSup beta q k = ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d => bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  have hreg (v : Boltzmann.Velocity d) :
      LowerSemicontinuousOn (fun x : Boltzmann.Position d => bolIntegrand beta q (x, v))
        {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)} := by
    have hc : Continuous (fun x : Boltzmann.Position d => bolIntegrand beta q (x, v)) :=
      (ENNReal.continuous_const_mul
        (show ENNReal.ofReal (Real.exp (beta * ‖v‖ ^ 2)) ≠ ⊤ from ENNReal.ofReal_ne_top)).comp
          (hcontinuous v)
    exact hc.lowerSemicontinuous.lowerSemicontinuousOn _
  rw [bolLocalSup_eq_iSup_essSup_position_of_spatial_lowerSemicontinuousOn beta q k hreg]
  apply iSup_congr
  intro v
  apply essSup_congr_ae
  filter_upwards [ae_restrict_of_ae (hequal v)] with x hx
  exact congrArg (fun a : ℝ≥0∞ => maxwellianWeight beta (x, v) * a) hx

/-- Exact ordinary norm transport to the literal unweighted spatial-
essential lattice sum of the original density, including infinite values. -/
theorem bolNorm_eq_tsum_iSup_essSup_position_of_continuous_representative
    {d : ℕ} (beta : ℝ) (f q : NonnegativePhaseDensity d)
    (hcontinuous : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d => q (x, v)))
    (hequal : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      q (x, v) = f (x, v)) :
    bolNorm beta q = ∑' k : Fin d → ℤ, ⨆ v : Boltzmann.Velocity d,
      essSup (fun x : Boltzmann.Position d => bolIntegrand beta f (x, v))
        (volume.restrict {x : Boltzmann.Position d | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  unfold bolNorm
  apply tsum_congr
  intro k
  exact bolLocalSup_eq_iSup_essSup_position_of_continuous_representative
    beta f q k hcontinuous hequal

end

end Boltzmann.Estimates

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Estimates MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The original theorem-facing inputs give a finite ordinary density
Bol norm for any representative with the stated PROVED representation
fields. This neither asserts its existence nor changes the original
exceptional point values. The numerical coefficient is the actual-source
spatial-essential density coefficient, with zero horizon retained. -/
theorem theoremOneClassical_bolNorm_continuous_representative_le_and_ne_top
    {d : ℕ} {beta T A B₀ : ℝ} {f : TimeDependentDensity d}
    (f₀ : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hd : 2 ≤ d) (hcover : LatticeBallsCover d)
    (hbeta : 0 < beta) (hT : 0 ≤ T)
    (bound : maxwellianEssSupBound beta A f T)
    (regularity : Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B₀ f₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) (q : NonnegativePhaseDensity d)
    (hcontinuous : ∀ v : Boltzmann.Velocity d,
      Continuous (fun x : Boltzmann.Position d => q (x, v)))
    (hequal : ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      q (x, v) = f t (x, v)) :
    bolNorm beta q ≤ theoremOneSpatialEssentialDensityCoefficient beta T A B₀ d ∧
      bolNorm beta q ≠ ⊤ := by
  rw [bolNorm_eq_tsum_iSup_essSup_position_of_continuous_representative
    beta (f t) q hcontinuous hequal]
  exact ⟨theoremOneClassical_spatialEssential_density_tsum_le
    f₀ solution hd hcover hbeta hT bound regularity ht,
    theoremOneClassical_spatialEssential_density_tsum_ne_top
      f₀ solution hd hcover hbeta hT bound regularity ht⟩

end

end Boltzmann.Main
