module

public import Boltzmann.Estimates.SpatialMassWeight
public import Boltzmann.Estimates.SpatialWeightedMass
public import Boltzmann.Kinetic.Mass
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Removing the spatial localization from a uniform mass bound

Source context: the actual phase measure and mass in (1.13), Theorem 1,
pages 5--7, and the complete Proposition A.1 proof, pages 188--189.

The auxiliary localization weights tend pointwise to one. Fatou's lemma
therefore transfers a bound UNIFORM over scales in (0,1] to the actual
unweighted totalMass, without assuming that mass finite beforehand.
The uniform bound is an explicit input here, not a claim about solutions.
No time propagation, mass identity, or solution-class bridge is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- Uniform bounds for the actual localized masses control the original
unweighted mass, including extended values. No finite-mass premise is used. -/
theorem totalMass_le_of_spatialWeightedMass_uniform
    {d : ℕ} {f : NonnegativePhaseDensity d} (hf : Measurable f)
    {M : ℝ≥0∞}
    (bound : ∀ a ∈ Set.Ioc (0 : ℝ) 1,
      spatialWeightedMass (fun x : Boltzmann.Position d ↦
        ENNReal.ofReal (spatialMassWeight a x)) f ≤ M) :
    totalMass f ≤ M := by
  let scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let F (n : ℕ) (z : Boltzmann.PhasePoint d) : ℝ≥0∞ :=
    ENNReal.ofReal (spatialMassWeight (scale n) z.1) * f z
  have hscale : Tendsto scale atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hmeas (n : ℕ) : Measurable (F n) := by
    apply Measurable.mul ?_ hf
    dsimp [F, spatialMassWeight]
    fun_prop
  have limit (z : Boltzmann.PhasePoint d) :
      Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) := by
    have hweight : Tendsto
        (fun n ↦ ENNReal.ofReal (spatialMassWeight (scale n) z.1)) atTop (𝓝 1) := by
      simpa only [ENNReal.ofReal_one, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 1).comp
          ((tendsto_spatialMassWeight_zero z.1).comp hscale)
    simpa only [F, one_mul] using
      ENNReal.Tendsto.mul_const hweight (Or.inl one_ne_zero)
  calc
    totalMass f = ∫⁻ z : Boltzmann.PhasePoint d, liminf (fun n ↦ F n z) atTop ∂volume := by
      apply lintegral_congr
      intro z
      exact (limit z).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ z : Boltzmann.PhasePoint d, F n z ∂volume) atTop :=
      lintegral_liminf_le hmeas
    _ ≤ M := by
      apply liminf_le_of_frequently_le'
      apply Filter.Eventually.frequently
      apply Filter.Eventually.of_forall
      intro n
      apply bound (scale n)
      constructor
      · dsimp [scale]
        positivity
      · dsimp [scale]
        apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- A finite uniform localization bound proves finite unweighted total
mass; the missing solution-specific bound is not assumed away. -/
theorem totalMass_ne_top_of_spatialWeightedMass_uniform
    {d : ℕ} {f : NonnegativePhaseDensity d} (hf : Measurable f)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (bound : ∀ a ∈ Set.Ioc (0 : ℝ) 1,
      spatialWeightedMass (fun x : Boltzmann.Position d ↦
        ENNReal.ofReal (spatialMassWeight a x)) f ≤ M) :
    totalMass f ≠ ⊤ :=
  ne_top_of_le_ne_top hM (totalMass_le_of_spatialWeightedMass_uniform hf bound)

end

end Boltzmann.Kinetic
