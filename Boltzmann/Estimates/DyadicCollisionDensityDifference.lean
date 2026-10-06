module

public import Boltzmann.Estimates.CollisionDensityDifferenceWeightedBound
public import Boltzmann.Estimates.BolCollisionLocalization
public import Boltzmann.Estimates.CollisionLocalizationIntegral

/-!
# Dyadic localization of the difference of two physical collision operators

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual quadratic collision formula and comparison
localization (A.7)--(A.10). The specified densities f and g are compared
at the SAME position. The difference density is literally ofReal of
the absolute difference of their real values, not a derivative surrogate.

Each background has its own specified pointwise Gaussian cap. The true
four-term polarization retains one difference and one background in
each term. A temporary velocity supremum of the difference at the SAME
position is multiplied through exactly before applying the existing
arbitrary-outgoing-velocity localizer. No termwise claim is extracted
from an aggregate, and no global modulus replaces the local difference.

The original closed unit cells, radius 2^n+2, dyadic weights, positive
kernel, full unnormalized sphere and coefficient four times one common
background amplitude are retained. Both physical finiteness certificates
precede the signed integral subtraction. Product Fubini is used only for
the explicitly measurable partner Gaussian envelope. No measurability
or finiteness of an uncountable local supremum is assumed.

This is a static extended comparison, not uniqueness, time evolution,
spatial differentiability or complete (A.5). The literal covering premise
and strictly positive time gap remain explicit; all extended bounds may
be infinite.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Localize the genuine four-term two-density majorant to neighboring
ordinary local suprema of its actual difference density. -/
theorem maxwellianWeight_mul_collisionDensityDifferenceMajorant_characteristic_le_dyadic
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (f g : NonnegativePhaseDensity d) {C : ℝ≥0∞}
    (sourceF : ∀ z : Boltzmann.PhasePoint d, maxwellianWeight betaEarlier z * f z ≤ C)
    (sourceG : ∀ z : Boltzmann.PhasePoint d, maxwellianWeight betaEarlier z * g z ≤ C)
    (k : Fin d → ℤ) (x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)) :
    maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal (collisionDensityDifferenceMajorant f g (x - r • v) v v₁ ω) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        (4 * C * ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier
                (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal |(f z).toReal - (g z).toReal|) j.1 := by
  let delta : NonnegativePhaseDensity d := fun z => ENNReal.ofReal |(f z).toReal - (g z).toReal|
  let D : ℝ≥0∞ := ⨆ u : Boltzmann.Velocity d, bolIntegrand betaEarlier delta (x - r • v, u)
  let S : ℝ≥0∞ := ∑' n : ℕ,
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
      ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, bolLocalSup betaEarlier delta j.1
  let L : ℝ≥0∞ := ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)))
  have hfactors : ∀ u ∈ ({v, v₁, Boltzmann.HardSphere.postVelocity v v₁ ω,
      Boltzmann.HardSphere.postPartnerVelocity v v₁ ω} : Set (Boltzmann.Velocity d)),
      maxwellianWeight betaEarlier (x - r • v, u) * f (x - r • v, u) ≤ C ∧
        maxwellianWeight betaEarlier (x - r • v, u) * g (x - r • v, u) ≤ C ∧
          maxwellianWeight betaEarlier (x - r • v, u) *
            ENNReal.ofReal |(f (x - r • v, u)).toReal - (g (x - r • v, u)).toReal| ≤ D := by
    intro u _hu
    exact ⟨sourceF (x - r • v, u), sourceG (x - r • v, u),
      le_iSup (fun w : Boltzmann.Velocity d => bolIntegrand betaEarlier delta (x - r • v, w)) u⟩
  have hraw := maxwellianWeight_mul_collisionDensityDifferenceMajorant_le
    hbase f g (x - r • v) v v₁ ω C D hfactors
  have hkernel : ENNReal.ofReal (collisionKernel v v₁ ω *
      Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) ≤
        ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (collisionKernel_nonneg v v₁ ω)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdecay (by positivity))
  have hlocal : ENNReal.ofReal (collisionKernel v v₁ ω *
      Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * D ≤ L * S := by
    calc
      _ ≤ ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * D :=
        mul_le_mul' hkernel le_rfl
      _ = ⨆ u : Boltzmann.Velocity d,
          ENNReal.ofReal (collisionKernel v v₁ ω *
            Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
              bolIntegrand betaEarlier delta (x - r • v, u) := ENNReal.mul_iSup _ _
      _ ≤ L * S := by
        apply iSup_le
        intro u
        exact collisionKernel_mul_bolIntegrand_characteristic_shift_le_dyadic
          hcover hc hr hrT delta k x v v₁ u ω hx
  calc
    _ ≤ (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)))) * (4 * C * D) := hraw
    _ = (4 * C * ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2))) *
        (ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * D) := by ring
    _ ≤ (4 * C * ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2))) * (L * S) :=
      mul_le_mul' le_rfl hlocal
    _ = _ := by dsimp only [L, S, delta]; ring

/-- The actual signed collision difference has the literal dyadic local
majorant of its actual density difference. Both physical certificates
are explicit, and no finite difference norm or mixed-product L1 is assumed. -/
theorem maxwellianWeight_mul_abs_collisionOperator_sub_characteristic_le_dyadic_of_pointwise_gaussian
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f g : NonnegativePhaseDensity d} (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞}
    (sourceF : ∀ z : Boltzmann.PhasePoint d,
      f z ≤ C * ENNReal.ofReal (Real.exp (-betaEarlier * ‖z.2‖ ^ 2)))
    (sourceG : ∀ z : Boltzmann.PhasePoint d,
      g z ≤ C * ENNReal.ofReal (Real.exp (-betaEarlier * ‖z.2‖ ^ 2)))
    (k : Fin d → ℤ) (x : Boltzmann.Position d)
    (v : Boltzmann.Velocity d) (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ))
    (finiteF : CollisionIntegralsFinite f (x - r • v) v)
    (finiteG : CollisionIntegralsFinite g (x - r • v) v) :
    maxwellianWeight betaTime (x, v) * ENNReal.ofReal
        |collisionOperator f (x - r • v) v finiteF -
          collisionOperator g (x - r • v) v finiteG| ≤
      4 * collisionLocalizationMass betaBase d * C *
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier
                (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal |(f z).toReal - (g z).toReal|) j.1 := by
  have hweighted (q : NonnegativePhaseDensity d)
      (source : ∀ z : Boltzmann.PhasePoint d,
        q z ≤ C * ENNReal.ofReal (Real.exp (-betaEarlier * ‖z.2‖ ^ 2)))
      (z : Boltzmann.PhasePoint d) : maxwellianWeight betaEarlier z * q z ≤ C := by
    apply (mul_le_mul' le_rfl (source z)).trans
    have hone : maxwellianWeight betaEarlier z *
        ENNReal.ofReal (Real.exp (-betaEarlier * ‖z.2‖ ^ 2)) = 1 := by
      rw [maxwellianWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
    calc
      _ = C * (maxwellianWeight betaEarlier z *
          ENNReal.ofReal (Real.exp (-betaEarlier * ‖z.2‖ ^ 2))) := by ring
      _ = C := by rw [hone, mul_one]
      _ ≤ C := le_rfl
  let D : ℝ≥0∞ := 4 * C *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier
            (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal |(f z).toReal - (g z).toReal|) j.1
  let M : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-betaBase * ‖p.1‖ ^ 2)) * D
  have hM : Measurable M := by unfold M; fun_prop
  have hprod := lintegral_prod
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := Boltzmann.HardSphere.collisionSphereMeasure d) M hM.aemeasurable
  calc
    _ ≤ maxwellianWeight betaTime (x, v) *
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
          ENNReal.ofReal (collisionDensityDifferenceMajorant f g (x - r • v) v p.1 p.2)
            ∂((volume : Measure (Boltzmann.Velocity d)).prod
              (Boltzmann.HardSphere.collisionSphereMeasure d)) :=
      mul_le_mul' le_rfl (ofReal_abs_collisionOperator_sub_le_densityDifference_lintegral
        hf hg (x - r • v) v finiteF finiteG)
    _ = ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        maxwellianWeight betaTime (x, v) *
          ENNReal.ofReal (collisionDensityDifferenceMajorant f g (x - r • v) v p.1 p.2)
            ∂((volume : Measure (Boltzmann.Velocity d)).prod
              (Boltzmann.HardSphere.collisionSphereMeasure d)) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d, M p
        ∂((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
      apply lintegral_mono
      intro p
      simpa only [M, D, mul_assoc] using
        maxwellianWeight_mul_collisionDensityDifferenceMajorant_characteristic_le_dyadic
          hcover hc hr hrT hbase hdecay f g (hweighted f sourceF) (hweighted g sourceG)
            k x v p.1 p.2 hx
    _ = collisionLocalizationMass betaBase d * D := by
      rw [hprod]
      exact lintegral_partnerSphere_gaussian_mul betaBase D
    _ = _ := by dsimp only [D]; ring

end

end Boltzmann.Estimates
