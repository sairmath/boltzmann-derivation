module

public import Boltzmann.Estimates.Section14ActualGainLossEquation
public import Boltzmann.Kinetic.IntervalDuhamel

/-! # Proposition 14.4: the prescribed mild solution in the same physical root coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section

private theorem gainPair_transport {d : ℕ} (s : ℝ) (rootPhase : PhasePoint d)
    (normal : HardSphere.CollisionNormal d) (partner : Velocity d) :
    freeTransport s (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).1 =
      ((freeTransport s rootPhase).1, HardSphere.postVelocity rootPhase.2 partner normal) ∧
    freeTransport s (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).2 =
      ((freeTransport s rootPhase).1, HardSphere.postPartnerVelocity rootPhase.2 partner normal) := by
  constructor <;> apply Prod.ext
  · change rootPhase.1 + s • (rootPhase.2 - HardSphere.postVelocity rootPhase.2 partner normal) +
      s • HardSphere.postVelocity rootPhase.2 partner normal = rootPhase.1 + s • rootPhase.2
    module
  · rfl
  · change rootPhase.1 + s • (rootPhase.2 - HardSphere.postPartnerVelocity rootPhase.2 partner normal) +
      s • HardSphere.postPartnerVelocity rootPhase.2 partner normal = rootPhase.1 + s • rootPhase.2
    module
  · rfl

private theorem lossPair_transport {d : ℕ} (s : ℝ) (rootPhase : PhasePoint d)
    (normal : HardSphere.CollisionNormal d) (partner : Velocity d) :
    freeTransport s (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).1 =
      freeTransport s rootPhase ∧
    freeTransport s (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).2 =
      ((freeTransport s rootPhase).1, partner) := by
  constructor
  · rfl
  · apply Prod.ext
    · change rootPhase.1 + s • (rootPhase.2 - partner) + s • partner = rootPhase.1 + s • rootPhase.2
      module
    · rfl

/-- The specified interval mild Boltzmann solution satisfies the very
same clock/velocity/full-sphere gain-loss equation as the actual tree
series after following its original free characteristic. The given mild
solution supplies its equation and collision finiteness; the root-branch
phase identifications are proved. Consumer: the actual P14.4 prescribed
solution comparison, then P6.1/Theorem1. -/
theorem section14_prescribedSolution_gain_loss_equation {d : ℕ} (tau : PositiveLayerWidth)
    {initial : NonnegativePhaseDensity d} {density : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution (tau.val : ℝ) initial density)
    (measurable : ∀ s ∈ paperSolutionTimeInterval (tau.val : ℝ), Measurable (density s))
    (time : ℝ) (member : time ∈ paperSolutionTimeInterval (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    (density time (freeTransport time rootPhase)).toReal = (initial rootPhase).toReal +
      ∫ s in Set.Ioo 0 time, ∫ partner : Velocity d, ∫ normal : HardSphere.CollisionNormal d,
        collisionKernel rootPhase.2 partner normal *
          ((density s (freeTransport s (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).1)).toReal *
            (density s (freeTransport s (section14BoltzmannBranchPair .C rootPhase (s, normal, partner)).2)).toReal -
          (density s (freeTransport s (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).1)).toReal *
            (density s (freeTransport s (section14BoltzmannBranchPair .O rootPhase (s, normal, partner)).2)).toReal)
          ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume := by
  rw [solution.characteristic_duhamel time member rootPhase,
    intervalIntegral.integral_of_le member.1, integral_Ioc_eq_integral_Ioo]
  apply congrArg (fun value : ℝ => (initial rootPhase).toReal + value)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have inRange : s ∈ paperSolutionTimeInterval (tau.val : ℝ) := ⟨hs.1.le, hs.2.le.trans member.2⟩
  rw [intervalCharacteristicCollision, intervalCollisionOperator_of_mem _ _ _ s inRange,
    collisionOperator_eq_iteratedIntegral (measurable s inRange)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro partner
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro normal
  dsimp only
  rw [(gainPair_transport s rootPhase normal partner).1, (gainPair_transport s rootPhase normal partner).2,
    (lossPair_transport s rootPhase normal partner).1, (lossPair_transport s rootPhase normal partner).2]
  rfl

end
end Boltzmann.Molecule
