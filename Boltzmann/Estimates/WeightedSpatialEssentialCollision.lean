module

public import Boltzmann.Estimates.FixedVelocitySpatialEssentialLoss
public import Boltzmann.Estimates.WeightedLatticeDyadic
public import Boltzmann.Estimates.CollisionLocalizationCoefficient

/-!
# Uniformly localized actual spatial-essential collision estimates

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially the lattice summation after (A.10). The actual
physical gain-minus-loss operator is bounded with every velocity outside
the spatial essential supremum. Genuine auxiliary weighted convolution
supplies a finite coefficient uniform for 0 <= lambda <= 1.

The density and its actual collision-domain certificates are explicit.
No ordinary norm, finite unweighted sum, evolved spatial or velocity
regularity, temporal measurability or desired evolution inequality is
assumed. The output retains arbitrary extended cell values. Removing
the auxiliary weights requires the separately proved monotone limit and
a uniform evolution estimate, not merely this collision estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

/-- The actual summed coefficient with uniform auxiliary localization. -/
def weightedSpatialCollisionCoefficient (beta A c T : ℝ) (d : ℕ) : ℝ≥0∞ :=
  2 * collisionLocalizationMass beta d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt c) * Real.exp (c / (8 * T))) *
      weightedLatticeDyadicCoefficient (c / (8 * T)) d

/-- The displayed coefficient is genuinely finite, independently of lambda
and of the density's ordinary or auxiliary norm. -/
theorem weightedSpatialCollisionCoefficient_ne_top
    {d : ℕ} {beta c T A : ℝ} (hbeta : 0 < beta) (hc : 0 < c) (hT : 0 < T) :
    weightedSpatialCollisionCoefficient beta A c T d ≠ ⊤ := by
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (collisionLocalizationMass_ne_top hbeta))
        ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
    (weightedLatticeDyadicCoefficient_ne_top (div_pos hc (by positivity)) d)

/-- Actual physical Q, all velocities outside spatial essSup, obeys the
uniformly weighted lattice estimate with the exact half-singular time
factor. The physical collision certificates are supplied at every point;
no density or collision spatial regularity is required. -/
theorem tsum_weighted_iSup_essSup_collisionOperator_characteristic_le
    {d : ℕ} (hcover : LatticeBallsCover d)
    {betaBase betaTime betaEarlier c r T A lambda : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hlambda : 0 ≤ lambda) (hlambdaone : lambda ≤ 1)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (finite : ∀ x : Boltzmann.Position d, ∀ v : Boltzmann.Velocity d,
      CollisionIntegralsFinite f x v) :
    (∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
      ⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ maxwellianWeight betaTime (x, v) *
          ENNReal.ofReal |collisionOperator f (x - r • v) v (finite _ _)|)
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
      weightedSpatialCollisionCoefficient betaBase A c T d *
        ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) *
          ∑' k : Fin d → ℤ, ENNReal.ofReal (latticeExponentialWeight lambda k) *
            ⨆ v : Boltzmann.Velocity d, essSup
              (fun x : Boltzmann.Position d ↦ bolIntegrand betaEarlier f (x, v))
              (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}) := by
  let L (k : Fin d → ℤ) : ℝ≥0∞ := ⨆ v : Boltzmann.Velocity d, essSup
    (fun x : Boltzmann.Position d ↦ bolIntegrand betaEarlier f (x, v))
    (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})
  let W (n : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2))
  let a (k : Fin d → ℤ) : ℝ≥0∞ := ENNReal.ofReal (latticeExponentialWeight lambda k)
  let C : ℝ≥0∞ := 2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)))
  have hlocal (k : Fin d → ℤ) :
      (⨆ v : Boltzmann.Velocity d, essSup
        (fun x : Boltzmann.Position d ↦ maxwellianWeight betaTime (x, v) *
          ENNReal.ofReal |collisionOperator f (x - r • v) v (finite _ _)|)
        (volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)})) ≤
        C * ∑' n : ℕ, W n *
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1 := by
    apply iSup_le
    intro v
    exact essSup_le_of_ae_le _
      ((forall_velocity_ae_position_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_le_spatialEssential_dyadic_of_essSup
        hcover hc hr hrT hbetaBase hdecay hf bound k v).mono fun x hx ↦ hx (finite _ _))
  have hsum :
      (∑' k : Fin d → ℤ, a k * ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1) ≤
        weightedLatticeDyadicCoefficient (c / (8 * T)) d * ∑' k, a k * L k := by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    simp_rw [mul_left_comm (a _) (W _), ENNReal.tsum_mul_left]
    exact tsum_dyadic_latticeExponentialWeight_neighborhood_le
      (div_pos hc (by linarith)) hlambda hlambdaone L
  calc
    _ ≤ ∑' k : Fin d → ℤ, a k * (C * ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1) :=
      ENNReal.tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (hlocal k)
    _ = C * (∑' k : Fin d → ℤ, a k * ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)}, L j.1) := by
      simp only [mul_left_comm (a _) C, ENNReal.tsum_mul_left]
    _ ≤ C * (weightedLatticeDyadicCoefficient (c / (8 * T)) d *
        ∑' k, a k * L k) := mul_le_mul' le_rfl hsum
    _ = _ := by
      dsimp only [C, weightedSpatialCollisionCoefficient, a, L]
      rw [collisionLocalization_timeFactor_eq_rpow hc.le hr T,
        ENNReal.ofReal_mul (by positivity)]
      ring

end

end Boltzmann.Estimates
