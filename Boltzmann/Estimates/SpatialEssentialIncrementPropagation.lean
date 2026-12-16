module

public import Boltzmann.Estimates.SpatialEssentialIncrementVolterra

/-!
# Propagation of the original all-velocity spatial-essential increment

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The original finite interval-classical solution is unchanged.
The scalar quantity is every velocity outside the full-space spatial
essential supremum of the actual weighted real spatial increment.

The genuine finite all-velocity spatial-AE Gaussian amplitude supplies
the preliminary finite bound and actual time measurability. The proved
original Duhamel comparison supplies the Volterra inequality, with both
time integrabilities before subtraction and actual singular time L1
before its real conversion. These are inputs to the existing bounded
measurable scalar comparison, not additional premises of this module.

The initial increment modulus is explicit and concerns only the original
initial density. The propagated coefficient depends on the finite
background amplitude, positive Gaussian reserve, decay rate, and time,
but not on the chosen spatial shift. The background amplitude is not
identified with a phase-essential source bound at exceptional velocities.

The last conclusion keeps every velocity before the spatial AE event.
It does not identify the original exceptional values, assert a common
spatial event for all velocities or shifts, establish velocity regularity,
or identify this quantity with the ordinary Bol norm. The target time is
in the literal closed physical interval, including zero and T = 0.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Boltzmann.Estimates
open scoped ENNReal

noncomputable section

variable {d : ℕ} {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f : TimeDependentDensity d}

/-- The actual all-velocity increment obeys the explicit real comparison.
Its preliminary bound, time measurability, and evolution inequality are
derived, while the initial modulus remains a genuine initial-data input. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_spatialDensityIncrement_toReal_le_exp_of_initial_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) {b c B : ℝ} (hb : 0 < b) (hc : 0 < c) (hB : 0 ≤ B)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    (hdecay : ∀ t ∈ paperSolutionTimeInterval T, ∀ s ∈ Ico 0 t,
      eta t - eta s ≤ -(c * (t - s)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d)
    (hinitial : (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume) ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖h‖)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta t) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v|) volume).toReal ≤
      2 * (B * ‖h‖) * Real.exp ((1 + 2 *
        (collisionIncrementGaussianCoefficient b C.toReal c d).toReal * Real.sqrt Real.pi) ^ 2 * t) := by
  let K : ℝ := (collisionIncrementGaussianCoefficient b C.toReal c d).toReal
  let w : ℝ → ℝ := fun s => (⨆ v : Boltzmann.Velocity d,
    essSup (fun x : Boltzmann.Position d => maxwellianWeight (eta s) (x, v) *
      ENNReal.ofReal |spatialDensityIncrement (f s) h x v|) volume).toReal
  have hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (solution.measurable_iSup_essSup_position_spatialDensityIncrement_toReal_on_interval
        eta heta h)).aestronglyMeasurable
  have hbounds : ∀ s ∈ Icc 0 T, 0 ≤ w s ∧ w s ≤ 2 * C.toReal := by
    intro s hs
    exact (iSup_essSup_position_spatialDensityIncrement_finite_real_bounds_of_forall_velocity_ae_bound
      hC (source s hs) h).2.2
  have hinitreal :
      (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
        maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume).toReal ≤
        B * ‖h‖ := by
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hinitial
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (norm_nonneg h)] using hreal
  have hvolterra : ∀ s ∈ Icc 0 T,
      w s ≤ B * ‖h‖ + K * ∫ u in (0 : ℝ)..s, (s - u) ^ (-1 / 2 : ℝ) * w u := by
    intro s hs
    exact (solution.iSup_essSup_position_spatialDensityIncrement_toReal_volterra_of_forall_velocity_ae_bound
      hd hb hc eta heta hlower hC source h s hs (hdecay s hs)).trans
        (add_le_add hinitreal le_rfl)
  exact le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
    (w := w) (B := B * ‖h‖) (C := K) (M := 2 * C.toReal)
    (ht.1.trans ht.2) (mul_nonneg hB (norm_nonneg h)) ENNReal.toReal_nonneg
    hw hbounds hvolterra t ht

/-- The genuinely finite all-velocity spatial-essential increment obeys
an extended modulus whose coefficient is independent of the spatial shift. -/
theorem FiniteIntervalClassicalBoltzmannSolution.iSup_essSup_position_spatialDensityIncrement_le_exp_mul_norm_of_initial_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) {b c B : ℝ} (hb : 0 < b) (hc : 0 < c) (hB : 0 ≤ B)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    (hdecay : ∀ t ∈ paperSolutionTimeInterval T, ∀ s ∈ Ico 0 t,
      eta t - eta s ≤ -(c * (t - s)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d)
    (hinitial : (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume) ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖h‖)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta t) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v|) volume) ≤
      ENNReal.ofReal (2 * B * Real.exp ((1 + 2 *
        (collisionIncrementGaussianCoefficient b C.toReal c d).toReal * Real.sqrt Real.pi) ^ 2 * t)) *
          ENNReal.ofReal ‖h‖ := by
  have hfinite :=
    (iSup_essSup_position_spatialDensityIncrement_finite_real_bounds_of_forall_velocity_ae_bound
      hC (source t ht) h).2.1
  have hreal := solution.iSup_essSup_position_spatialDensityIncrement_toReal_le_exp_of_initial_bound
    hd hb hc hB eta heta hlower hdecay hC source h hinitial t ht
  calc
    _ = ENNReal.ofReal
        (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
          maxwellianWeight (eta t) (x, v) *
            ENNReal.ofReal |spatialDensityIncrement (f t) h x v|) volume).toReal :=
      (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal (2 * (B * ‖h‖) * Real.exp ((1 + 2 *
        (collisionIncrementGaussianCoefficient b C.toReal c d).toReal * Real.sqrt Real.pi) ^ 2 * t)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Every fixed velocity has the propagated spatial-AE increment modulus.
The numerical coefficient is independent of the spatial shift; no common
all-velocity spatial exceptional event or original pointwise regularity is inferred. -/
theorem FiniteIntervalClassicalBoltzmannSolution.forall_velocity_ae_position_spatialDensityIncrement_le_exp_mul_norm_of_initial_bound
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hd : 2 ≤ d) {b c B : ℝ} (hb : 0 < b) (hc : 0 < c) (hB : 0 ≤ B)
    (eta : ℝ → ℝ) (heta : ContinuousOn eta (paperSolutionTimeInterval T))
    (hlower : ∀ s ∈ paperSolutionTimeInterval T, b ≤ eta s)
    (hdecay : ∀ t ∈ paperSolutionTimeInterval T, ∀ s ∈ Ico 0 t,
      eta t - eta s ≤ -(c * (t - s)))
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      ∀ᵐ x : Boltzmann.Position d ∂volume, maxwellianWeight (eta s) (x, v) * f s (x, v) ≤ C)
    (h : Boltzmann.Position d)
    (hinitial : (⨆ v : Boltzmann.Velocity d, essSup (fun x : Boltzmann.Position d =>
      maxwellianWeight (eta 0) (x, v) * ENNReal.ofReal |spatialDensityIncrement initial h x v|) volume) ≤
        ENNReal.ofReal B * ENNReal.ofReal ‖h‖)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      maxwellianWeight (eta t) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v| ≤
        ENNReal.ofReal (2 * B * Real.exp ((1 + 2 *
          (collisionIncrementGaussianCoefficient b C.toReal c d).toReal * Real.sqrt Real.pi) ^ 2 * t)) *
            ENNReal.ofReal ‖h‖ := by
  have hbound := solution.iSup_essSup_position_spatialDensityIncrement_le_exp_mul_norm_of_initial_bound
    hd hb hc hB eta heta hlower hdecay hC source h hinitial t ht
  intro v
  filter_upwards [ENNReal.ae_le_essSup (fun x : Boltzmann.Position d =>
    maxwellianWeight (eta t) (x, v) * ENNReal.ofReal |spatialDensityIncrement (f t) h x v|)] with x hx
  exact hx.trans ((le_iSup
    (fun u : Boltzmann.Velocity d => essSup (fun y : Boltzmann.Position d =>
      maxwellianWeight (eta t) (y, u) * ENNReal.ofReal |spatialDensityIncrement (f t) h y u|) volume) v).trans hbound)

end

end Boltzmann.Kinetic
