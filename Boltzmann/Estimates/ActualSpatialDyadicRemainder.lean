module

public import Boltzmann.Estimates.ActualUniformSpatialSectors
public import Boltzmann.Estimates.ActualBottomLocalizedClockVolume

/-!
# All original spatial sectors of the actual capped dyadic remainder

The actual quantitative alpha coefficient bound, not pointwise
finiteness, controls the SAME capped literal trace. Both
finite majorants are chosen before alpha, dyadic indices, choices,
orientations, selected parameters, presentations and the full-real event.
The original Y/clock factors, rho and counts, and unnormalized normal
measure remain literal. C, Cstar and Cv are supplied real values. This is
coarse capped finiteness, not spatial coverage, a cap-tail estimate, a
common constant factory, or a sharp epsilon/log gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualSpatialDyadicRemainder

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule Section10
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedSelectedTerminalMap
open ActualMixedUnweightedTrace ActualTerminalNamedAngularSource
open ActualCappedSectorConsumer ActualUniformSpatialSectors
open ActualBottomLocalizationWeights ActualEndDyadicSupremum
open scoped ENNReal BigOperators

noncomputable section

/-- Uniform finite majorants for the all-alpha gamma/16-weighted dyadic
supremum and gamma/8-weighted dyadic sum of the SAME actual capped literal
remainder. Neither the alpha sum nor a finite continuation is assumed. -/
theorem exists_actual_spatial_dyadic_remainder_bounds {d : ℕ}
    (ctx : MainEstimateCommonContext d) (M : LabeledMolecule)
    (full : M.data.IsFull) (lowest : 1 ≤ M.data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling M.data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) M.wellFormed labels ctx.parameters.epsilon)
    (gamma : ℝ) (gammaPositive : 0 < gamma) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (C Cstar Cv : ℝ)
    (ell : ℕ) (highest : M.data.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    {tree : CutTree M.data M.wellFormed} (selection : Selection tree)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon) (L : ℝ) (hL : 0 ≤ L) :
    let selected := selectedTerminalComponents selection
    let normals := Measure.pi (fun _ : ↥selected => HardSphere.collisionSphereMeasure d)
    let clockBound := ENNReal.ofReal
      (((Real.sqrt gamma)⁻¹ * C * (ctx.parameters.tau.1 : ℝ)) ^ M.data.incidence.atomCount *
        |Real.log ctx.parameters.epsilon| ^ (Cstar * ((M.definition71Rho : ℝ) +
          ((Finset.univ \ selectedOriginalAtoms selection).card : ℝ))))
    let Ybound := fun n : ↥M.data.incidence.endEdges → ℕ => ENNReal.ofReal
      (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
        |Real.log ctx.parameters.epsilon| ^
          ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)) *
        ∏ edge : ↥M.data.incidence.endEdges, ((2 : ℝ) ^ n edge) ^ d)
    ∃ supremumBound sumBound : ℝ≥0∞, supremumBound < ∞ ∧ sumBound < ∞ ∧
      ∀ (choices : Choices selection) (orientations : Orientations selection)
        (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d M.data.incidence)),
      let J := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
          (n : ↥M.data.incidence.endEdges → ℕ)
          (omega : ↥selected → HardSphere.CollisionNormal d)
          (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) =>
        let theta := (terminalCoordinates selection d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          (cappedSectorLiteralTest ctx M.data M.wellFormed full lowest labels initialLinks
            alpha gamma selection choices orientations theta presentations event n L)
      let remainder := fun (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
          (n : ↥M.data.incidence.endEdges → ℕ) =>
        ∫⁻ omega, Ybound n * clockBound *
          (⨆ time, ⨆ velocity, J alpha n omega time velocity) ∂normals
      (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        ⨆ n : ↥M.data.incidence.endEdges → ℕ,
          (∏ edge : ↥M.data.incidence.endEdges,
            ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))) *
              remainder alpha n) ≤ supremumBound ∧
      (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        ∑' n : ↥M.data.incidence.endEdges → ℕ,
          (∏ edge : ↥M.data.incidence.endEdges,
            ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ n edge) ^ 2))) *
              remainder alpha n) ≤ sumBound := by
  intro selected normals clockBound Ybound
  obtain ⟨bound, finite, uniform⟩ := exists_uniform_all_spatial_sector_bound
    ctx M.data M.wellFormed full lowest labels initialLinks gamma comparison
    ell highest layer h61 bolConstant horizonTime gradientBound standing horizon
    selection hd he L hL
  let p : ℝ≥0∞ := ∑' k : ℕ,
    ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ k) ^ 2)) *
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)
  have pFinite : p < ∞ := by
    apply lt_top_iff_ne_top.mpr
    have known := tsum_dyadicGaussian_mul_affine_pow_ne_top
      (theta := gamma / 16) (a := 1) (b := 0)
      (by positivity) (by norm_num) (by norm_num) d
    simpa only [one_mul, add_zero] using known
  let half := fun n : ↥M.data.incidence.endEdges → ℕ =>
    ∏ edge : ↥M.data.incidence.endEdges,
      ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2))
  let yBase : ℝ :=
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ M.data.incidence.atomCount *
      |Real.log ctx.parameters.epsilon| ^
        ((1 + 8 * (d : ℝ) * max 0 Cv) * ((Finset.univ \ selected).card : ℝ)))
  have yNonnegative : 0 ≤ yBase := by
    dsimp only [yBase]
    positivity
  have ySplit (n : ↥M.data.incidence.endEdges → ℕ) :
      Ybound n = ENNReal.ofReal yBase *
        ∏ edge : ↥M.data.incidence.endEdges, ENNReal.ofReal (((2 : ℝ) ^ n edge) ^ d) := by
    change ENNReal.ofReal (yBase * ∏ edge : ↥M.data.incidence.endEdges,
      ((2 : ℝ) ^ n edge) ^ d) = _
    rw [ENNReal.ofReal_mul yNonnegative,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  have polynomialBound (n : ↥M.data.incidence.endEdges → ℕ) :
      half n * Ybound n ≤ ENNReal.ofReal yBase * p ^ M.data.incidence.endEdges.card := by
    rw [ySplit]
    calc
      _ = ENNReal.ofReal yBase *
          ∏ edge : ↥M.data.incidence.endEdges,
            (ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ n edge) ^ 2)) *
              ENNReal.ofReal (((2 : ℝ) ^ n edge) ^ d)) := by
        rw [Finset.prod_mul_distrib]
        dsimp only [half]
        ac_rfl
      _ ≤ ENNReal.ofReal yBase * ∏ _edge : ↥M.data.incidence.endEdges, p := by
        apply mul_le_mul' le_rfl
        apply Finset.prod_le_prod
        intro edge _member
        exact ENNReal.le_tsum (f := fun k : ℕ =>
          ENNReal.ofReal (Real.exp (-(gamma / 16) * ((2 : ℝ) ^ k) ^ 2)) *
            ENNReal.ofReal (((2 : ℝ) ^ k) ^ d)) (n edge)
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have normalFinite : normals Set.univ < ∞ := by
    dsimp only [normals]
    exact measure_lt_top _ _
  let localBound := ENNReal.ofReal yBase * p ^ M.data.incidence.endEdges.card *
    clockBound * bound * normals Set.univ
  have localFinite : localBound < ∞ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top pFinite.ne))) ENNReal.ofReal_lt_top)
        finite) normalFinite
  let mass := ∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
    bottomLocalizationCoefficient ctx M.data lowest alpha
  have massBound := tsum_bottomLocalizationCoefficient_le_of_earlier ctx M.data
    M.wellFormed lowest ell highest layer h61 bolConstant horizonTime gradientBound standing horizon
  have massFinite : mass < ∞ :=
    massBound.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)))
  let q := dyadicGaussianConstant gamma ^ M.data.incidence.endEdges.card
  have qFinite : q < ∞ :=
    lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (dyadicGaussianConstant_ne_top gammaPositive))
  have totalFinite : mass * localBound < ∞ := ENNReal.mul_lt_top massFinite localFinite
  refine ⟨mass * localBound, q * (mass * localBound), totalFinite,
    ENNReal.mul_lt_top qFinite totalFinite, ?_⟩
  intro choices orientations presentations event J remainder
  have each (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) (omega : ↥selected → HardSphere.CollisionNormal d) :
      (⨆ time, ⨆ velocity, J alpha n omega time velocity) ≤
        bottomLocalizationCoefficient ctx M.data lowest alpha * bound := by
    refine iSup_le (fun time => iSup_le (fun velocity => ?_))
    exact (uniform choices orientations presentations event).1 alpha
      ((terminalCoordinates selection d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))) n
  have remainderBound (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) :
      remainder alpha n ≤ Ybound n * clockBound *
        (bottomLocalizationCoefficient ctx M.data lowest alpha * bound) * normals Set.univ := by
    calc
      _ ≤ ∫⁻ _omega, Ybound n * clockBound *
          (bottomLocalizationCoefficient ctx M.data lowest alpha * bound) ∂normals :=
        lintegral_mono (fun omega => mul_le_mul' le_rfl (each alpha n omega))
      _ = _ := lintegral_const _
  have weighted (alpha : M.data.incidence.BottomEnd → (Fin d → ℤ))
      (n : ↥M.data.incidence.endEdges → ℕ) :
      half n * remainder alpha n ≤
        bottomLocalizationCoefficient ctx M.data lowest alpha * localBound := by
    calc
      _ ≤ half n * (Ybound n * clockBound *
          (bottomLocalizationCoefficient ctx M.data lowest alpha * bound) * normals Set.univ) :=
        mul_le_mul' le_rfl (remainderBound alpha n)
      _ = bottomLocalizationCoefficient ctx M.data lowest alpha *
          ((half n * Ybound n) * clockBound * bound * normals Set.univ) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl
        (mul_le_mul' (mul_le_mul' (mul_le_mul' (polynomialBound n) le_rfl) le_rfl) le_rfl)
  have spatialSup : (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
      ⨆ n, half n * remainder alpha n) ≤ mass * localBound := by
    calc
      _ ≤ ∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
          bottomLocalizationCoefficient ctx M.data lowest alpha * localBound :=
        ENNReal.tsum_le_tsum (fun alpha => iSup_le (weighted alpha))
      _ = _ := ENNReal.tsum_mul_right
  refine ⟨spatialSup, ?_⟩
  calc
    _ ≤ ∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        q * (⨆ n, half n * remainder alpha n) :=
      ENNReal.tsum_le_tsum (fun alpha =>
        allEnd_tsum_product_gaussian_mul_le_pow_mul_iSup M.data.incidence gamma (remainder alpha))
    _ = q * (∑' alpha : M.data.incidence.BottomEnd → (Fin d → ℤ),
        ⨆ n, half n * remainder alpha n) := ENNReal.tsum_mul_left
    _ ≤ q * (mass * localBound) := mul_le_mul' le_rfl spatialSup

end

end Boltzmann.Estimates.ActualSpatialDyadicRemainder
