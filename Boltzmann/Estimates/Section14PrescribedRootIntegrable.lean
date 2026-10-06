module

public import Boltzmann.Estimates.Section14PrescribedRootEquation

/-! # Proposition 14.4: the prescribed solution's actual joint root integral -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- The prescribed density's literal root gain-loss expression along
its original characteristic, in the same variables as the actual series. -/
def section14PrescribedGainLossIntegrand {d : ℕ} (density : TimeDependentDensity d) (time : ℝ)
    (rootPhase : PhasePoint d) (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) : ℝ :=
  if parameters.1 ∈ Set.Ioo 0 time then
    collisionKernel rootPhase.2 parameters.2.2 parameters.2.1 *
      ((density parameters.1 (freeTransport parameters.1 (section14BoltzmannBranchPair .C rootPhase parameters).1)).toReal *
        (density parameters.1 (freeTransport parameters.1 (section14BoltzmannBranchPair .C rootPhase parameters).2)).toReal -
      (density parameters.1 (freeTransport parameters.1 (section14BoltzmannBranchPair .O rootPhase parameters).1)).toReal *
        (density parameters.1 (freeTransport parameters.1 (section14BoltzmannBranchPair .O rootPhase parameters).2)).toReal)
  else 0

private theorem pairGaussian {d : ℕ} (b : ℝ) (kind : AtomKind) (rootPhase : PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    Real.exp (-b * ‖(section14BoltzmannBranchPair kind rootPhase parameters).1.2‖ ^ 2) *
      Real.exp (-b * ‖(section14BoltzmannBranchPair kind rootPhase parameters).2.2‖ ^ 2) =
        Real.exp (-b * ‖rootPhase.2‖ ^ 2) * Real.exp (-b * ‖parameters.2.2‖ ^ 2) := by
  cases kind with
  | O => rfl
  | C =>
      change Real.exp (-b * ‖HardSphere.postVelocity rootPhase.2 parameters.2.2 parameters.2.1‖ ^ 2) *
        Real.exp (-b * ‖HardSphere.postPartnerVelocity rootPhase.2 parameters.2.2 parameters.2.1‖ ^ 2) = _
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
        HardSphere.postCollision_energy _ _ _ (HardSphere.CollisionNormal.norm_coe parameters.2.1)]

/-- The specified density's joint root source is integrable from its
joint measurability and Gaussian envelope. This supplies the second
actual integrability certificate for the P14.4 difference comparison. -/
theorem integrable_section14PrescribedGainLossIntegrand {d : ℕ} (density : TimeDependentDensity d)
    (measurable : Measurable (fun p : ℝ × PhasePoint d => density p.1 p.2))
    {b C : ℝ} (positive : 0 < b) (amplitudeNonnegative : 0 ≤ C) (time : ℝ)
    (source : ∀ s ∈ Set.Ioo 0 time, ∀ phase : PhasePoint d,
      (density s phase).toReal ≤ C * Real.exp (-b * ‖phase.2‖ ^ 2)) (rootPhase : PhasePoint d) :
    Integrable (section14PrescribedGainLossIntegrand density time rootPhase)
      ((volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) := by
  have first (kind : AtomKind) : Measurable (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      (density p.1 (freeTransport p.1 (section14BoltzmannBranchPair kind rootPhase p).1)).toReal) := by
    apply ENNReal.measurable_toReal.comp
    apply measurable.comp (f := fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      (p.1, freeTransport p.1 (section14BoltzmannBranchPair kind rootPhase p).1))
    cases kind <;> simp only [section14BoltzmannBranchPair, freeTransport,
      HardSphere.postVelocity, HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient] <;> fun_prop
  have second (kind : AtomKind) : Measurable (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      (density p.1 (freeTransport p.1 (section14BoltzmannBranchPair kind rootPhase p).2)).toReal) := by
    apply ENNReal.measurable_toReal.comp
    apply measurable.comp (f := fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      (p.1, freeTransport p.1 (section14BoltzmannBranchPair kind rootPhase p).2))
    cases kind <;> simp only [section14BoltzmannBranchPair, freeTransport,
      HardSphere.postVelocity, HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient] <;> fun_prop
  have kernel : Measurable (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      collisionKernel rootPhase.2 p.2.2 p.2.1) := by
    unfold collisionKernel HardSphere.collisionCoefficient
    fun_prop
  have measurableSource : Measurable (section14PrescribedGainLossIntegrand density time rootPhase) :=
    Measurable.ite (measurableSet_Ioo.preimage measurable_fst)
      (kernel.mul (((first .C).mul (second .C)).sub ((first .O).mul (second .O)))) measurable_const
  apply ((integrable_section14RootGaussianIntegrand positive time rootPhase).const_mul (2 * C ^ 2)).mono'
    measurableSource.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro parameters
  by_cases member : parameters.1 ∈ Set.Ioo 0 time
  · let pair := fun kind => section14BoltzmannBranchPair kind rootPhase parameters
    let Q := fun phase : PhasePoint d => (density parameters.1 (freeTransport parameters.1 phase)).toReal
    have cap (phase : PhasePoint d) : Q phase ≤ C * Real.exp (-b * ‖phase.2‖ ^ 2) := by
      exact source parameters.1 member (freeTransport parameters.1 phase)
    have product (kind : AtomKind) : Q (pair kind).1 * Q (pair kind).2 ≤
        C ^ 2 * (Real.exp (-b * ‖rootPhase.2‖ ^ 2) * Real.exp (-b * ‖parameters.2.2‖ ^ 2)) := by
      apply (mul_le_mul (cap (pair kind).1) (cap (pair kind).2) ENNReal.toReal_nonneg
        (mul_nonneg amplitudeNonnegative (Real.exp_nonneg _))).trans_eq
      calc
        _ = C ^ 2 * (Real.exp (-b * ‖(pair kind).1.2‖ ^ 2) *
          Real.exp (-b * ‖(pair kind).2.2‖ ^ 2)) := by ring
        _ = _ := by rw [pairGaussian]
    have difference : |Q (pair .C).1 * Q (pair .C).2 - Q (pair .O).1 * Q (pair .O).2| ≤
        2 * C ^ 2 * (Real.exp (-b * ‖rootPhase.2‖ ^ 2) * Real.exp (-b * ‖parameters.2.2‖ ^ 2)) := by
      have triangle := abs_sub (Q (pair .C).1 * Q (pair .C).2) (Q (pair .O).1 * Q (pair .O).2)
      rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at triangle
      exact triangle.trans ((add_le_add (product .C) (product .O)).trans_eq (by ring))
    simp only [Real.norm_eq_abs, section14PrescribedGainLossIntegrand, section14RootGaussianIntegrand, ite_eq_left member,
      abs_mul, abs_of_nonneg (collisionKernel_nonneg _ _ _)]
    exact (mul_le_mul_of_nonneg_left difference (collisionKernel_nonneg _ _ _)).trans_eq (by
      unfold collisionKernel HardSphere.collisionCoefficient
      ring)
  · simp only [section14PrescribedGainLossIntegrand, section14RootGaussianIntegrand, ite_eq_right member, norm_zero, mul_zero, le_refl]

/-- The prescribed actual mild solution has the same joint root-integral
form as the actual series, with its joint integrability proved from the
Gaussian source. Consumer: the actual P14.4 difference comparison. -/
theorem section14_prescribedSolution_eq_rootIntegral {d : ℕ} (tau : PositiveLayerWidth)
    {initial : NonnegativePhaseDensity d} {density : TimeDependentDensity d}
    (solution : IntervalMildBoltzmannSolution (tau.val : ℝ) initial density)
    (measurable : Measurable (fun p : ℝ × PhasePoint d => density p.1 p.2))
    {b C : ℝ} (positive : 0 < b) (amplitudeNonnegative : 0 ≤ C)
    (source : ∀ s ∈ paperSolutionTimeInterval (tau.val : ℝ), ∀ phase : PhasePoint d,
      (density s phase).toReal ≤ C * Real.exp (-b * ‖phase.2‖ ^ 2))
    (time : ℝ) (member : time ∈ paperSolutionTimeInterval (tau.val : ℝ)) (rootPhase : PhasePoint d) :
    (density time (freeTransport time rootPhase)).toReal = (initial rootPhase).toReal +
      ∫ parameters, section14PrescribedGainLossIntegrand density time rootPhase parameters
        ∂((volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) := by
  rw [section14_prescribedSolution_gain_loss_equation tau solution
    (fun s _ => measurable.comp measurable_prodMk_left) time member rootPhase]
  apply congrArg (fun value : ℝ => (initial rootPhase).toReal + value)
  symm
  have integrable := integrable_section14PrescribedGainLossIntegrand density measurable positive amplitudeNonnegative time
    (fun s hs phase => source s ⟨hs.1.le, hs.2.le.trans member.2⟩ phase) rootPhase
  rw [integral_prod _ integrable, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [integrable.prod_right_ae] with s slice
  rw [integral_prod_symm _ slice]
  by_cases inside : s ∈ Set.Ioo 0 time
  · simp only [Set.indicator_of_mem inside, section14PrescribedGainLossIntegrand, ite_eq_left inside]
  · simp only [Set.indicator_of_notMem inside, section14PrescribedGainLossIntegrand, ite_eq_right inside, integral_zero]

end
end Boltzmann.Molecule
