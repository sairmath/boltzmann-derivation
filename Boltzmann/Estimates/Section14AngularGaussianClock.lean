module

public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Boltzmann.Molecule.Section14SignedAngularClocks
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Section 14: exact whole-clock Gaussian angular volume

The independent native angular product is split into the entire time
tuple and all sphere/velocity pairs. Gaussian integration gives the
literal unnormalized sphere/Gaussian mass at every original atom. The
signed clock permutation retains every constraint of the original D.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

private theorem finite_product_integral {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [SigmaFinite mu] {f : X → ℝ≥0∞} (hf : Measurable f) (count : ℕ) :
    (∫⁻ values : Fin count → X, ∏ index, f (values index) ∂Measure.pi (fun _ : Fin count => mu)) =
      (∫⁻ value, f value ∂mu) ^ count := by
  induction count with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.pi_empty_univ, one_mul, pow_zero]
  | succ count ih =>
      let chart := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (count + 1) => X) 0
      have preserving := (measurePreserving_piFinSuccAbove (fun _ : Fin (count + 1) => mu) 0).symm
      have hprod : Measurable (fun values : Fin count → X => ∏ index, f (values index)) := by fun_prop
      have hfull : Measurable (fun values : Fin (count + 1) → X => ∏ index, f (values index)) := by fun_prop
      calc
        _ = ∫⁻ pair : X × (Fin count → X), ∏ index, f (chart.symm pair index)
            ∂mu.prod (Measure.pi (fun _ : Fin count => mu)) := (preserving.lintegral_comp hfull).symm
        _ = ∫⁻ pair : X × (Fin count → X), f pair.1 * ∏ index, f (pair.2 index)
            ∂mu.prod (Measure.pi (fun _ : Fin count => mu)) := by
          apply lintegral_congr
          intro pair
          change (∏ index, f (@Fin.insertNth count (fun _ => X) 0 pair.1 pair.2 index)) = _
          rw [Fin.insertNth_zero', Fin.prod_univ_succ]
          rfl
        _ = (∫⁻ value, f value ∂mu) * (∫⁻ values : Fin count → X, ∏ index, f (values index)
            ∂Measure.pi (fun _ : Fin count => mu)) := lintegral_prod_mul hf.aemeasurable hprod.aemeasurable
        _ = _ := by rw [ih, pow_succ]; ac_rfl

private theorem normal_velocity_gaussian (d : ℕ) (beta : ℝ) :
    (∫⁻ pair : HardSphere.CollisionNormal d × Velocity d,
      ENNReal.ofReal (Real.exp (-beta * ‖pair.2‖ ^ 2))
      ∂(HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) =
      Estimates.collisionLocalizationMass beta d := by
  have hf : Measurable (fun pair : HardSphere.CollisionNormal d × Velocity d =>
      ENNReal.ofReal (Real.exp (-beta * ‖pair.2‖ ^ 2))) := by fun_prop
  rw [lintegral_prod _ hf.aemeasurable]
  change (∫⁻ _ : HardSphere.CollisionNormal d, Estimates.gaussianMass beta d
    ∂HardSphere.collisionSphereMeasure d) = _
  rw [lintegral_const]
  rfl

/-- Exact integration of all angular Gaussians while preserving an
arbitrary measurable test of the WHOLE original atom-time tuple. -/
theorem section14_lintegral_angular_gaussian_wholeClock
    {M : RawIncidence} (schedule : M.Definition73AtomLinearization) (d : ℕ) (beta : ℝ)
    {G : Definition73RealAtomTimes M → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ parameters : Fin M.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d),
      G (section14SignedAngularAtomTimes schedule (fun index => (parameters index).1)) *
        ∏ index, ENNReal.ofReal (Real.exp (-beta * ‖(parameters index).2.2‖ ^ 2))
      ∂Measure.pi (fun _ : Fin M.atomCount =>
        (volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))))) =
      (∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume M) *
        Estimates.collisionLocalizationMass beta d ^ M.atomCount := by
  let I := Fin M.atomCount
  let X := HardSphere.CollisionNormal d × Velocity d
  let mu : Measure X := (HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))
  letI : SigmaFinite mu := by dsimp only [mu]; infer_instance
  letI : ∀ _ : I, SigmaFinite mu := fun _ => inferInstance
  have preserving := measurePreserving_arrowProdEquivProdArrow ℝ X I
    (fun _ : I => (volume : Measure ℝ)) (fun _ : I => mu)
  let clock := fun times : I → ℝ => G (section14SignedAngularAtomTimes schedule times)
  have hclock : Measurable clock := hG.comp (measurePreserving_section14SignedAngularAtomTimes schedule).measurable
  let gaussian := fun pair : X => ENNReal.ofReal (Real.exp (-beta * ‖pair.2‖ ^ 2))
  have hgaussian : Measurable gaussian := by dsimp only [gaussian]; fun_prop
  let density := fun pairs : I → X => ∏ index, gaussian (pairs index)
  have hdensity : Measurable density := by dsimp only [density]; fun_prop
  have separated := preserving.lintegral_comp (hclock.comp measurable_fst |>.mul (hdensity.comp measurable_snd))
  calc
    _ = ∫⁻ pair : (I → ℝ) × (I → X), clock pair.1 * density pair.2
        ∂(Measure.pi (fun _ : I => (volume : Measure ℝ))).prod (Measure.pi (fun _ : I => mu)) := separated
    _ = (∫⁻ times : I → ℝ, clock times ∂Measure.pi (fun _ : I => (volume : Measure ℝ))) *
        (∫⁻ pairs : I → X, density pairs ∂Measure.pi (fun _ : I => mu)) :=
      lintegral_prod_mul hclock.aemeasurable hdensity.aemeasurable
    _ = _ := by
      have clocks : (∫⁻ times : I → ℝ, clock times ∂Measure.pi (fun _ : I => (volume : Measure ℝ))) =
          ∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume M :=
        section14_lintegral_signedAngular_wholeClock schedule hG
      have masses := finite_product_integral mu hgaussian M.atomCount
      have one : (∫⁻ pair : X, gaussian pair ∂mu) = Estimates.collisionLocalizationMass beta d :=
        normal_velocity_gaussian d beta
      exact congrArg₂ (· * ·) clocks (masses.trans (congrArg (fun value : ℝ≥0∞ => value ^ M.atomCount) one))

end

end Boltzmann.Molecule
