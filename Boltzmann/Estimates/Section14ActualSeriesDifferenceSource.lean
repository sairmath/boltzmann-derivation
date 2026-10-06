module

public import Boltzmann.Estimates.Section14ActualSeriesGaussianBound
public import Boltzmann.Estimates.Section14PrescribedRootEquation

/-! # Proposition 14.4: polarization of the actual series/prescribed-solution root difference -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic
open scoped ENNReal
noncomputable section

private theorem product_difference_bound {a b c d X Y C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hX : 0 ≤ X)
    (backgroundB : |b| ≤ C * Y) (backgroundC : |c| ≤ C * X)
    (differenceA : |a - c| ≤ D * X) (differenceB : |b - d| ≤ D * Y) :
    |a * b - c * d| ≤ 2 * C * D * X * Y := by
  calc
    _ = |(a - c) * b + c * (b - d)| := congrArg abs (by ring)
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ (D * X) * (C * Y) + (C * X) * (D * Y) :=
      add_le_add (mul_le_mul differenceA backgroundB (abs_nonneg _) (mul_nonneg hD hX))
        (mul_le_mul backgroundC differenceB (abs_nonneg _) (mul_nonneg hC hX))
    _ = _ := by ring

private theorem pairGaussian {d : ℕ} (eta : ℝ) (kind : AtomKind) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    Real.exp (-eta * ‖(section14BoltzmannBranchPair kind rootPhase parameters).1.2‖ ^ 2) *
      Real.exp (-eta * ‖(section14BoltzmannBranchPair kind rootPhase parameters).2.2‖ ^ 2) =
        Real.exp (-eta * ‖rootPhase.2‖ ^ 2) * Real.exp (-eta * ‖parameters.2.2‖ ^ 2) := by
  cases kind with
  | O => rfl
  | C =>
      change Real.exp (-eta * ‖HardSphere.postVelocity rootPhase.2 parameters.2.2 parameters.2.1‖ ^ 2) *
        Real.exp (-eta * ‖HardSphere.postPartnerVelocity rootPhase.2 parameters.2.2 parameters.2.1‖ ^ 2) = _
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
        HardSphere.postCollision_energy _ _ _ (HardSphere.CollisionNormal.norm_coe parameters.2.1)]

/-- The actual series/prescribed-density root difference has the physical
four-factor Gaussian majorant. The series background bound is produced
from its actual coefficient series; D controls only the input difference
at the earlier clock. Consumer: the uniform Gaussian difference argument
identifying P14.4's actual series with the prescribed solution. -/
theorem section14ActualSeries_root_difference_bound
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time s : ℝ) (clock : s ∈ Set.Ioo 0 time)
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤)
    (smallTime : 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) *
      (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal < 1)
    (density : TimeDependentDensity d) (eta C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (etaLe : eta ≤ section14IntermediateBeta L beta previous)
    (amplitude : (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal /
      (1 - 4096 * (section14FirstLayerTreeConstant d T beta * Real.sqrt (tau.val : ℝ)) *
        (bolNormReal (Boltzmann.layerBeta L beta previous) input).toReal) ≤ C)
    (densityBound : ∀ phase : PhasePoint d, (density s phase).toReal ≤ C * Real.exp (-eta * ‖phase.2‖ ^ 2))
    (differenceBound : ∀ phase : PhasePoint d,
      |section14ActualTreeSeries tau s input phase - (density s (freeTransport s phase)).toReal| ≤
        D * Real.exp (-eta * ‖phase.2‖ ^ 2))
    (rootPhase : PhasePoint d) (normal : HardSphere.CollisionNormal d) (partner : Velocity d) :
    |section14ActualGainLossIntegrand tau time input rootPhase (s, normal, partner) -
      collisionKernel rootPhase.2 partner normal *
        ((density s (freeTransport s (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).1)).toReal *
          (density s (freeTransport s (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).2)).toReal -
        (density s (freeTransport s (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).1)).toReal *
          (density s (freeTransport s (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).2)).toReal)| ≤
      (4 * C * D) * collisionKernel rootPhase.2 partner normal *
        Real.exp (-eta * ‖rootPhase.2‖ ^ 2) * Real.exp (-eta * ‖partner‖ ^ 2) := by
  let F := section14ActualTreeSeries tau s input
  let Q := fun phase : PhasePoint d => (density s (freeTransport s phase)).toReal
  have capF (phase : PhasePoint d) : |F phase| ≤ C * Real.exp (-eta * ‖phase.2‖ ^ 2) := by
    have bound := section14ActualTreeSeries_abs_bound hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange s input measurable spatial finite smallTime phase
    have exponent : Real.exp (-section14IntermediateBeta L beta previous * ‖phase.2‖ ^ 2) ≤
        Real.exp (-eta * ‖phase.2‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖phase.2‖]
    exact bound.trans (mul_le_mul amplitude exponent (Real.exp_nonneg _) hC)
  have capQ (phase : PhasePoint d) : |Q phase| ≤ C * Real.exp (-eta * ‖phase.2‖ ^ 2) := by
    simpa only [Q, abs_of_nonneg ENNReal.toReal_nonneg, freeTransport_velocity] using densityBound (freeTransport s phase)
  let pair := fun kind => section14BoltzmannBranchPair kind rootPhase (s, normal, partner)
  have branch (kind : AtomKind) :
      |F (pair kind).1 * F (pair kind).2 - Q (pair kind).1 * Q (pair kind).2| ≤
        2 * C * D * (Real.exp (-eta * ‖rootPhase.2‖ ^ 2) * Real.exp (-eta * ‖partner‖ ^ 2)) := by
    have bound := product_difference_bound hC hD (Real.exp_nonneg _)
      (capF (pair kind).2) (capQ (pair kind).1) (differenceBound (pair kind).1) (differenceBound (pair kind).2)
    apply bound.trans_eq
    rw [mul_assoc (2 * C * D), pairGaussian]
  have difference : |(F (pair .C).1 * F (pair .C).2 - F (pair .O).1 * F (pair .O).2) -
      (Q (pair .C).1 * Q (pair .C).2 - Q (pair .O).1 * Q (pair .O).2)| ≤
      4 * C * D * (Real.exp (-eta * ‖rootPhase.2‖ ^ 2) * Real.exp (-eta * ‖partner‖ ^ 2)) := by
    calc
      _ = |(F (pair .C).1 * F (pair .C).2 - Q (pair .C).1 * Q (pair .C).2) -
          (F (pair .O).1 * F (pair .O).2 - Q (pair .O).1 * Q (pair .O).2)| := congrArg abs (by ring)
      _ ≤ _ := (abs_sub _ _).trans ((add_le_add (branch .C) (branch .O)).trans_eq (by ring))
  dsimp only [section14ActualGainLossIntegrand]
  rw [ite_eq_left clock, ← mul_sub, abs_mul, abs_of_nonneg (collisionKernel_nonneg _ _ _)]
  exact (mul_le_mul_of_nonneg_left difference (collisionKernel_nonneg _ _ _)).trans_eq (by ring)

end
end Boltzmann.Molecule
