module

public import Boltzmann.Estimates.CollisionSpatialIncrementWeightedBound
public import Boltzmann.Estimates.BolCollisionLocalization

/-!
# Dyadic localization of the actual spatial collision increment

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual spatial translation comparison and localization
steps (A.7)--(A.10). The difference density below is literally ofReal
of the absolute difference of the two real density values.

The existing genuine four-term polarization is retained. Each background
factor uses the specified pointwise weighted Gaussian cap, including its
shifted position. Each actual difference factor is bounded by the
velocity supremum at THAT spatial position. Exact multiplication through
this supremum lets the arbitrary-outgoing-velocity one-density localizer
act on the actual difference density. This temporary position-dependent
supremum is not a global Lipschitz constant or a desired local bound.
No termwise assertion is extracted from an aggregate estimate.

The literal closed unit lattice cell, nearby radius 2^n+2, Gaussian
dyadic weights, actual positive kernel and full unnormalized sphere are
unchanged. Both physical finiteness certificates justify the signed
collision subtraction before integration. A genuinely measurable partner
Gaussian envelope is used for product Fubini, so no measurability or
finiteness of an uncountable ordinary local supremum is assumed.

The result has exactly four times one background amplitude and preserves
the nearby ordinary local suprema of the ACTUAL difference density.
No time evolution, desired increment modulus, finite ordinary norm,
spatial or velocity regularity, gradient bound, or complete (A.5) is assumed.
The literal covering premise and strictly positive time gap stay explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual four-term absolute majorant localizes to the original
neighboring-cell suprema of its actual difference density. The background
amplitude and local supremum may be infinite; no global modulus is used. -/
theorem maxwellianWeight_mul_collisionSpatialIncrementMajorant_characteristic_le_dyadic
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (q : NonnegativePhaseDensity d) {C : ℝ≥0∞}
    (source : ∀ z : Boltzmann.PhasePoint d, maxwellianWeight betaEarlier z * q z ≤ C)
    (h : Boltzmann.Position d) (k : Fin d → ℤ) (x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)) :
    maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal (collisionSpatialIncrementMajorant q h (x - r • v) v v₁ ω) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        (4 * C * ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier
                (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|) j.1 := by
  let delta : NonnegativePhaseDensity d := fun z => ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|
  let D : ℝ≥0∞ := ⨆ u : Boltzmann.Velocity d, bolIntegrand betaEarlier delta (x - r • v, u)
  let S : ℝ≥0∞ := ∑' n : ℕ,
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
      ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, bolLocalSup betaEarlier delta j.1
  let L : ℝ≥0∞ := ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)))
  have hfactors : ∀ u ∈ ({v, v₁, Boltzmann.HardSphere.postVelocity v v₁ ω,
      Boltzmann.HardSphere.postPartnerVelocity v v₁ ω} : Set (Boltzmann.Velocity d)),
      maxwellianWeight betaEarlier (x - r • v, u) * q (x - r • v, u) ≤ C ∧
        maxwellianWeight betaEarlier (x - r • v, u) * q (x - r • v + h, u) ≤ C ∧
          maxwellianWeight betaEarlier (x - r • v, u) *
            ENNReal.ofReal |spatialDensityIncrement q h (x - r • v) u| ≤ D := by
    intro u _hu
    exact ⟨source (x - r • v, u), source (x - r • v + h, u),
      le_iSup (fun w : Boltzmann.Velocity d => bolIntegrand betaEarlier delta (x - r • v, w)) u⟩
  have hraw := maxwellianWeight_mul_collisionSpatialIncrementMajorant_le
    hbase q h (x - r • v) v v₁ ω C D hfactors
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

/-- At the actual characteristic position, the physical signed collision
increment is bounded by the dyadic nearby-cell sum of the ACTUAL spatial
difference density. Both physical certificates precede the true integral
subtraction, and the four-term background coefficient remains exactly 4*C. -/
theorem maxwellianWeight_mul_abs_collisionOperator_spatial_sub_characteristic_le_dyadic_of_pointwise_gaussian
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {q : NonnegativePhaseDensity d} (hq : Measurable q) {C : ℝ≥0∞}
    (source : ∀ z : Boltzmann.PhasePoint d,
      q z ≤ C * ENNReal.ofReal (Real.exp (-betaEarlier * ‖z.2‖ ^ 2)))
    (h : Boltzmann.Position d) (k : Fin d → ℤ) (x : Boltzmann.Position d)
    (v : Boltzmann.Velocity d) (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ))
    (finiteBase : CollisionIntegralsFinite q (x - r • v) v)
    (finiteShift : CollisionIntegralsFinite q (x - r • v + h) v) :
    maxwellianWeight betaTime (x, v) * ENNReal.ofReal
        |collisionOperator q (x - r • v + h) v finiteShift -
          collisionOperator q (x - r • v) v finiteBase| ≤
      4 * collisionLocalizationMass betaBase d * C *
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier
                (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|) j.1 := by
  have hweighted (z : Boltzmann.PhasePoint d) : maxwellianWeight betaEarlier z * q z ≤ C := by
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
            (fun z : Boltzmann.PhasePoint d => ENNReal.ofReal |spatialDensityIncrement q h z.1 z.2|) j.1
  let M : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (-betaBase * ‖p.1‖ ^ 2)) * D
  have hM : Measurable M := by unfold M; fun_prop
  have hprod := lintegral_prod
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := Boltzmann.HardSphere.collisionSphereMeasure d) M hM.aemeasurable
  calc
    _ ≤ maxwellianWeight betaTime (x, v) *
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
          ENNReal.ofReal (collisionSpatialIncrementMajorant q h (x - r • v) v p.1 p.2)
            ∂((volume : Measure (Boltzmann.Velocity d)).prod
              (Boltzmann.HardSphere.collisionSphereMeasure d)) :=
      mul_le_mul' le_rfl (ofReal_abs_collisionOperator_spatial_sub_le_lintegral
        hq h (x - r • v) v finiteBase finiteShift)
    _ = ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        maxwellianWeight betaTime (x, v) *
          ENNReal.ofReal (collisionSpatialIncrementMajorant q h (x - r • v) v p.1 p.2)
            ∂((volume : Measure (Boltzmann.Velocity d)).prod
              (Boltzmann.HardSphere.collisionSphereMeasure d)) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d, M p
        ∂((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
      apply lintegral_mono
      intro p
      simpa only [M, D, mul_assoc] using
        maxwellianWeight_mul_collisionSpatialIncrementMajorant_characteristic_le_dyadic
          hcover hc hr hrT hbase hdecay q hweighted h k x v p.1 p.2 hx
    _ = collisionLocalizationMass betaBase d * D := by
      rw [hprod]
      exact lintegral_partnerSphere_gaussian_mul betaBase D
    _ = _ := by dsimp only [D]; ring

end

end Boltzmann.Estimates
