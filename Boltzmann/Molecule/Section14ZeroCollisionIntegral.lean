module

public import Boltzmann.Molecule.Section14ZeroCollisionFormula

/-!
# Equation (14.20): change of variables in the actual local integral

The original zero-radius surface source is integrated in the paper's
positive-flux coordinates. The whole test, including its physical clock
restriction and both child inputs, is retained. The measure is the existing
unnormalized signed-time/sphere/velocity product; no kernel is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

/-- The actual nonnegative zero-radius source in (14.18), with an arbitrary
whole clock-and-pair test, equals the physical positive-flux expression. -/
theorem section14_lintegral_zero_surface_branch {d : ℕ} (kind : AtomKind) (slot : Fin 2)
    (anchor : PhasePoint d) {Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      let draw := section14AngularSurfaceDraw kind slot 0 anchor parameters
      draw.2.2 * Q draw.2.1
      ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) =
    ∫⁻ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      ENNReal.ofReal (max ⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0) *
        Q (parameters.1, if slot = 0 then section14BoltzmannBranchPair kind anchor parameters
          else (section14BoltzmannBranchPair kind anchor parameters).swap)
      ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) := by
  let integrand := fun parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
    let draw := section14AngularSurfaceDraw kind slot 0 anchor parameters
    draw.2.2 * Q draw.2.1
  have hdraw := (measurable_section14AngularSurfaceDraw (d := d) kind slot 0).comp
    (f := fun parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d) => (anchor, parameters))
    (measurable_const.prodMk measurable_id)
  have hintegrand : Measurable integrand := hdraw.snd.snd.mul (hQ.comp hdraw.snd.fst)
  calc
    _ = ∫⁻ parameters, integrand (section14BoltzmannAngularEquiv kind parameters)
        ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) :=
      ((measurePreserving_section14BoltzmannAngularEquiv d kind).lintegral_comp hintegrand).symm
    _ = _ := by
      apply lintegral_congr
      intro parameters
      dsimp only [integrand]
      rw [section14_zero_surface_boltzmann]

/-- The same exact source equality for the signed real integral, retaining
its whole physical-time test and ordered child factors. -/
theorem section14_integral_zero_surface_branch {d : ℕ} (kind : AtomKind) (slot : Fin 2)
    (anchor : PhasePoint d) (Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ) :
    (∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      let draw := section14AngularSurfaceDraw kind slot 0 anchor parameters
      draw.2.2.toReal * Q draw.2.1
      ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) =
    ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      max ⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
        Q (parameters.1, if slot = 0 then section14BoltzmannBranchPair kind anchor parameters
          else (section14BoltzmannBranchPair kind anchor parameters).swap)
      ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) := by
  let integrand := fun parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
    let draw := section14AngularSurfaceDraw kind slot 0 anchor parameters
    draw.2.2.toReal * Q draw.2.1
  calc
    _ = ∫ parameters, integrand (section14BoltzmannAngularEquiv kind parameters)
        ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) :=
      ((measurePreserving_section14BoltzmannAngularEquiv d kind).integral_comp' integrand).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun parameters => by
        dsimp only [integrand]
        rw [section14_zero_surface_boltzmann]
        dsimp only
        rw [ENNReal.toReal_ofReal (le_max_right _ _)]

/-- The two literal child factors in (14.20), with the actual clock in (0,t).
For C the pair is the post-collision gain pair; for O it is the loss pair. -/
theorem section14_integral_zero_surface_child_product {d : ℕ} (kind : AtomKind)
    (anchor : PhasePoint d) (time : ℝ) (f g : ℝ → PhasePoint d → ℝ) :
    (∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      let draw := section14AngularSurfaceDraw kind 0 0 anchor parameters
      draw.2.2.toReal * if draw.2.1.1 ∈ Set.Ioo 0 time then
        f draw.2.1.1 draw.2.1.2.1 * g draw.2.1.1 draw.2.1.2.2 else 0
      ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d)))) =
    ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      max ⟪anchor.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
        if parameters.1 ∈ Set.Ioo 0 time then
          f parameters.1 (section14BoltzmannBranchPair kind anchor parameters).1 *
          g parameters.1 (section14BoltzmannBranchPair kind anchor parameters).2 else 0
      ∂(volume : Measure ℝ).prod ((HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))) := by
  simpa only [ite_true] using section14_integral_zero_surface_branch kind 0 anchor
    (fun output => if output.1 ∈ Set.Ioo 0 time then f output.1 output.2.1 * g output.1 output.2.2 else 0)

end
end Boltzmann.Molecule
