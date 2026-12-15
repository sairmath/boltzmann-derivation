module

public import Boltzmann.Molecule.NativeTerminalPositionMarginal
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exact weighted terminal-position density on an actual residual branch


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the native substitution following (9.45). The genuine
two-point injectivity and derivative estimates supply a measurable inverse
on the actual terminal-position image. Ordinary Euclidean change of
variables retains both the inverse residual determinant and the inverse
absolute clock-gap power, rather than replacing the determinant by a bound.

The weight is arbitrary measurable ENNReal, including infinity. The image
indicator is retained, and the inverse is only constrained on that image;
its measurable extension also exists when the branch is empty. This is a
fixed-parameter native-volume identity. It does not assert joint inverse
measurability in outer parameters, a physical prescribed-boundary source,
or a singular-fiber/Dirac identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTerminalPositionExactDensity

open MeasureTheory HardSphere NativeTerminalPositionMap
open HardSphere.NativePositionResidualDerivative
open HardSphere.NativePositionResidualInjectivity
open HardSphere.NativePositionResidualJacobian
open HardSphere.NativePositionResidualChangeVariables
open scoped ENNReal

noncomputable section

private theorem weighted_scaled_branch
    {d : ℕ} {f phi : Velocity d → Velocity d} {s : Set (Velocity d)}
    (hs : MeasurableSet s)
    (derivative : ∀ v ∈ s, HasFDerivAt f (fderiv ℝ f v) v)
    (injective : Set.InjOn f s)
    (determinantPositive : ∀ v ∈ s, 0 < |(fderiv ℝ f v).det|)
    {clock : ℝ} (gap : clock ≠ 0)
    (positionReadback : ∀ v, phi v = clock • f v) :
    MeasurableSet (phi '' s) ∧
      ∃ inverse : Position d → Velocity d, Measurable inverse ∧
        (∀ v ∈ s, inverse (phi v) = v) ∧
        (∀ x ∈ phi '' s, inverse x ∈ s ∧ phi (inverse x) = x) ∧
        ∀ W : Velocity d → ℝ≥0∞, Measurable W →
          let density := (phi '' s).indicator (fun x =>
            (ENNReal.ofReal (|clock| ^ d))⁻¹ *
              (ENNReal.ofReal |(fderiv ℝ f (inverse x)).det|)⁻¹ * W (inverse x))
          Measurable density ∧
            Measure.map phi ((volume.restrict s).withDensity W) =
              (volume : Measure (Position d)).withDensity density := by
  classical
  have derivativeWithin : ∀ v ∈ s, HasFDerivWithinAt f (fderiv ℝ f v) s v :=
    fun v hv => (derivative v hv).hasFDerivWithinAt
  have residualEmbedding : MeasurableEmbedding (s.domRestrict f) :=
    measurableEmbedding_of_fderivWithin hs derivativeWithin injective
  have scalarEmbedding : MeasurableEmbedding (fun z : Velocity d => clock • z) :=
    measurableEmbedding_const_smul₀ gap
  have positionEmbedding : MeasurableEmbedding (s.domRestrict phi) := by
    have same : s.domRestrict phi = (fun z : Velocity d => clock • z) ∘ s.domRestrict f := by
      funext v
      exact positionReadback v
    rw [same]
    exact scalarEmbedding.comp residualEmbedding
  have imageMeasurable : MeasurableSet (phi '' s) := by
    rw [← Set.range_domRestrict]
    exact positionEmbedding.measurableSet_range
  have residualImageMeasurable : MeasurableSet (f '' s) := by
    rw [← Set.range_domRestrict]
    exact residualEmbedding.measurableSet_range
  obtain ⟨inverse, inverseMeasurable, inverseEq⟩ :=
    positionEmbedding.exists_measurable_extend
      (measurable_subtype_coe : Measurable (fun v : s => (v : Velocity d)))
      (fun _ => inferInstance)
  have inverseLeft (v : Velocity d) (hv : v ∈ s) : inverse (phi v) = v :=
    congrFun inverseEq ⟨v, hv⟩
  refine ⟨imageMeasurable, inverse, inverseMeasurable, inverseLeft, ?_, ?_⟩
  · rintro x ⟨v, hv, rfl⟩
    rw [inverseLeft v hv]
    exact ⟨hv, rfl⟩
  intro W hW
  let J : Velocity d → ℝ≥0∞ := fun v => ENNReal.ofReal |(fderiv ℝ f v).det|
  let K : ℝ≥0∞ := (ENNReal.ofReal (|clock| ^ d))⁻¹
  let D : Position d → ℝ≥0∞ := fun x => (J (inverse x))⁻¹ * W (inverse x)
  have hJ : Measurable J :=
    ENNReal.measurable_ofReal.comp
      ((ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)).abs)
  have hD : Measurable D := ((hJ.comp inverseMeasurable).inv).mul
    (hW.comp inverseMeasurable)
  have Kfinite : K ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos (abs_pos.mpr gap) d)).ne'
  have densityEq :
      (phi '' s).indicator (fun x => K * (J (inverse x))⁻¹ * W (inverse x)) =
        (phi '' s).indicator (fun x => K * D x) := by
    congr 1
    funext x
    exact mul_assoc _ _ _
  change Measurable ((phi '' s).indicator (fun x => K * (J (inverse x))⁻¹ * W (inverse x))) ∧
    Measure.map phi ((volume.restrict s).withDensity W) =
      (volume : Measure (Position d)).withDensity
        ((phi '' s).indicator (fun x => K * (J (inverse x))⁻¹ * W (inverse x)))
  rw [densityEq]
  refine ⟨(measurable_const.mul hD).indicator imageMeasurable, ?_⟩
  have continuousOnPosition : ContinuousOn phi s := by
    have same : phi = fun v => clock • f v := funext positionReadback
    rw [same]
    intro v hv
    exact ((continuousAt_const : ContinuousAt (fun _ : Velocity d => clock) v).smul
      (derivative v hv).continuousAt).continuousWithinAt
  have positionAE : AEMeasurable phi ((volume.restrict s).withDensity W) :=
    (continuousOnPosition.aemeasurable hs).mono_ac
      (withDensity_absolutelyContinuous (volume.restrict s) W)
  have imageMembership (z : Velocity d) : clock • z ∈ phi '' s ↔ z ∈ f '' s := by
    constructor
    · rintro ⟨v, hv, equal⟩
      exact ⟨v, hv, scalarEmbedding.injective ((positionReadback v).symm.trans equal)⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, positionReadback v⟩
  have scaling :
      Measure.map (fun z : Velocity d => clock • z) volume =
        K • (volume : Measure (Position d)) := by
    rw [Measure.map_addHaar_smul volume gap, finrank_euclideanSpace_fin,
      abs_inv, abs_pow,
      ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr gap) d)]
  apply Measure.ext_of_lintegral
  intro H hH
  have jacobian := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Velocity d)) hs derivativeWithin injective
    (fun z => D (clock • z) * H (clock • z))
  have recoveredIntegral :
      (∫⁻ z in f '' s, D (clock • z) * H (clock • z)
          ∂(volume : Measure (Velocity d))) =
        ∫⁻ v in s, W v * H (phi v) ∂(volume : Measure (Velocity d)) := by
    refine jacobian.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem hs] with v hv
    have Jnonzero : J v ≠ 0 := (ENNReal.ofReal_pos.mpr (determinantPositive v hv)).ne'
    change J v * (D (clock • f v) * H (clock • f v)) = W v * H (phi v)
    rw [← positionReadback v]
    dsimp only [D]
    rw [inverseLeft v hv]
    rw [← mul_assoc, ← mul_assoc,
      ENNReal.mul_inv_cancel Jnonzero ENNReal.ofReal_ne_top, one_mul]
  have scaledIntegral :
      (∫⁻ z in f '' s, D (clock • z) * H (clock • z)
          ∂(volume : Measure (Velocity d))) =
        K * ∫⁻ x in phi '' s, D x * H x ∂(volume : Measure (Position d)) := by
    calc
      _ = ∫⁻ z, ((phi '' s).indicator (fun x => D x * H x)) (clock • z)
          ∂(volume : Measure (Velocity d)) := by
        rw [← lintegral_indicator residualImageMeasurable]
        apply lintegral_congr
        intro z
        by_cases hz : z ∈ f '' s
        · simp only [Set.indicator_of_mem hz,
            Set.indicator_of_mem ((imageMembership z).mpr hz)]
        · simp only [Set.indicator_of_notMem hz,
            Set.indicator_of_notMem (mt (imageMembership z).mp hz)]
      _ = ∫⁻ x, (phi '' s).indicator (fun x => D x * H x) x
          ∂Measure.map (fun z : Velocity d => clock • z) volume :=
        (scalarEmbedding.lintegral_map _).symm
      _ = _ := by
        rw [scaling, lintegral_smul_measure, smul_eq_mul,
          lintegral_indicator imageMeasurable]
  calc
    (∫⁻ x, H x ∂Measure.map phi ((volume.restrict s).withDensity W)) =
        ∫⁻ v in s, W v * H (phi v) ∂(volume : Measure (Velocity d)) :=
      (lintegral_map' hH.aemeasurable positionAE).trans
        (lintegral_withDensity_eq_lintegral_mul₀' hW.aemeasurable
          (hH.comp_aemeasurable positionAE))
    _ = K * ∫⁻ x in phi '' s, D x * H x ∂(volume : Measure (Position d)) :=
      recoveredIntegral.symm.trans scaledIntegral
    _ = ∫⁻ x, H x ∂(volume : Measure (Position d)).withDensity
        ((phi '' s).indicator (fun x => K * D x)) := by
      rw [withDensity_indicator imageMeasurable,
        lintegral_withDensity_eq_lintegral_mul _
          (show Measurable (fun x : Position d => K * D x) from measurable_const.mul hD) hH]
      simp only [Pi.mul_apply, mul_assoc]
      exact (lintegral_const_mul' K (fun x => D x * H x) Kfinite).symm

/-- A dimension-only threshold yields the exact weighted native terminal-
position pushforward on the genuine separated two-hemisphere branch.
The measurable inverse is derived, not supplied, and the density retains
the actual image and both exact inverse-Jacobian factors. -/
theorem exists_positive_threshold_weighted_terminalPositionMap_density (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∀ (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
        (initial : PhasePoint d) (terminalVelocity : Velocity d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
        (gamma : ℝ), 0 < gamma → timeG - timeF ≠ 0 →
        |epsilon / (timeG - timeF)| * (16 / gamma + 16 / gamma) ≤ delta →
        let uF : Velocity d :=
          ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
        let uG : Velocity d :=
          ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
        let f := nativeResidualMap n0 refF refG epsilon timeF timeG
          initial (0, terminalVelocity) uF uG
        let phi := terminalPositionMap n0 refF refG epsilon timeF timeG
          initial terminalVelocity uF uG
        let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧
          gamma ≤ ‖terminalVelocity - v‖ ∧
          inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
          inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
        MeasurableSet s ∧ MeasurableSet (phi '' s) ∧
          ∃ inverse : Position d → Velocity d, Measurable inverse ∧
            (∀ v ∈ s, inverse (phi v) = v) ∧
            (∀ x ∈ phi '' s, inverse x ∈ s ∧ phi (inverse x) = x) ∧
            ∀ W : Velocity d → ℝ≥0∞, Measurable W →
              let density := (phi '' s).indicator (fun x =>
                (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
                  (ENNReal.ofReal |(fderiv ℝ f (inverse x)).det|)⁻¹ * W (inverse x))
              Measurable density ∧
                Measure.map phi ((volume.restrict s).withDensity W) =
                  (volume : Measure (Position d)).withDensity density := by
  obtain ⟨delta, deltaPositive, deltaSmall, determinant⟩ :=
    exists_positive_threshold_abs_det_nativeResidualMap_ge_half d
  refine ⟨delta, deltaPositive, deltaSmall, ?_⟩
  intro n0 refF refG epsilon timeF timeG initial terminalVelocity thetaF thetaG
    gamma gammaPositive gap coefficientSmall
  let uF : Velocity d := ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
  let uG : Velocity d := ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let terminal : PhasePoint d := (0, terminalVelocity)
  let f := nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal uF uG
  let phi := terminalPositionMap n0 refF refG epsilon timeF timeG
    initial terminalVelocity uF uG
  let s := {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧ gamma ≤ ‖terminalVelocity - v‖ ∧
    inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
    inner ℝ (refG : Velocity d) (terminalVelocity - v) ≤ 0}
  have unitF : ‖uF‖ = 1 := by
    change ‖(thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere thetaF
  have unitG : ‖uG‖ = 1 := by
    change ‖(thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere thetaG
  have small : |epsilon / (timeG - timeF)| *
      (16 * ‖uF‖ / gamma + 16 * ‖uG‖ / gamma) < 1 := by
    rw [unitF, unitG, mul_one]
    exact coefficientSmall.trans_lt (deltaSmall.trans_lt (by norm_num))
  obtain ⟨measurableBranch, _, _⟩ :=
    measurableSet_and_lintegral_image_nativeResidualMap_separated_branch
      n0 refF refG epsilon timeF timeG initial terminal uF uG gammaPositive small
  have derivative : ∀ v ∈ s, HasFDerivAt f (fderiv ℝ f v) v := by
    intro v hv
    have smooth := contDiffAt_nativeResidualMap n0 refF refG epsilon timeF timeG
      initial terminal uF uG v
      (norm_pos_iff.mp (gammaPositive.trans_le hv.1))
      (norm_pos_iff.mp (gammaPositive.trans_le hv.2.1)) hv.2.2.1 hv.2.2.2
    exact (smooth.differentiableAt (by simp)).hasFDerivAt
  have injective : Set.InjOn f s :=
    injOn_nativeResidualMap_separated_branch n0 refF refG epsilon timeF timeG
      initial terminal uF uG gammaPositive small
  have determinantPositive : ∀ v ∈ s, 0 < |(fderiv ℝ f v).det| := by
    intro v hv
    have coefficientAt : |epsilon / (timeG - timeF)| *
        (16 / ‖v - initial.2‖ + 16 / ‖terminalVelocity - v‖) ≤ delta :=
      (mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_left (by norm_num) gammaPositive hv.1)
        (div_le_div_of_nonneg_left (by norm_num) gammaPositive hv.2.1))
        (abs_nonneg _)).trans coefficientSmall
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (determinant n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG v
        (norm_pos_iff.mp (gammaPositive.trans_le hv.1))
        (norm_pos_iff.mp (gammaPositive.trans_le hv.2.1)) hv.2.2.1 hv.2.2.2 coefficientAt)
  have positionReadback (v : Velocity d) : phi v = (timeG - timeF) • f v := by
    simpa only [phi, f, terminal, sub_zero] using
      terminalPositionMap_sub_eq_clock_smul_nativeResidualMap n0 refF refG
        epsilon timeF timeG gap initial terminal uF uG v
  exact ⟨measurableBranch,
    weighted_scaled_branch measurableBranch derivative injective determinantPositive
      gap positionReadback⟩

end

end Boltzmann.Molecule.NativeTerminalPositionExactDensity
