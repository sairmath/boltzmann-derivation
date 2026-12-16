module

public import Boltzmann.Molecule.OriginalNonserialCCJointParameterSource
public import Boltzmann.Molecule.NativeTerminalPositionJointInverse
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Coefficient-one native ordering of the joint terminal-position density


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45). The initial phase and the terminal
position/velocity phase are placed outside the two original signed clocks
and the product of the two intrinsic reference-sphere measures.
Only nonnegative Tonelli and native position/velocity product volume are
used. No clock or sphere mass is inserted, and the coefficient is one.

The input is any jointly measurable ENNReal density on the literal joint
parameter/position carrier. The derived ordered density is measurable,
and the exact pairing permits infinite densities and boundary tests.
Neither scalar-flux variables nor additional scalar integrations are
introduced: those may already occur inside the supplied density.
The statement is a native product-measure identity, not a molecule source,
physical conditional, singular-fiber or operator identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeJointBoundaryReordering

open MeasureTheory HardSphere NativeTerminalPositionJointInverse
open OriginalNonserialCCJointParameterSource
open scoped ENNReal

noncomputable section

private theorem lintegral_clocks_velocity_sphere_position
    {d : ℕ} {S : Type*} [MeasurableSpace S] (sigma : Measure S) [SFinite sigma]
    {F : ((ℝ × ℝ) × (Velocity d × S)) × Position d → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ q, F q ∂((((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
      ((volume : Measure (Velocity d)).prod sigma)).prod
        (volume : Measure (Position d)))) =
      ∫⁻ terminal : PhasePoint d, ∫⁻ clocks : ℝ × ℝ, ∫⁻ theta : S,
        F ((clocks, (terminal.2, theta)), terminal.1) ∂sigma
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
        ∂(volume : Measure (PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have integratedPosition := hF.lintegral_prod_right'
    (ν := (volume : Measure (Position d)))
  have spherePosition (clocks : ℝ × ℝ) (v : Velocity d) :
      Measurable (fun q : S × Position d => F ((clocks, (v, q.1)), q.2)) :=
    hF.comp (by fun_prop)
  have profileBody : Measurable (fun q : ((ℝ × ℝ) × PhasePoint d) × S =>
      F ((q.1.1, (q.1.2.2, q.2)), q.1.2.1)) := hF.comp (by fun_prop)
  have profile := profileBody.lintegral_prod_right' (ν := sigma)
  calc
    _ = ∫⁻ clocks : ℝ × ℝ, ∫⁻ vs : Velocity d × S, ∫⁻ x : Position d,
        F ((clocks, vs), x) ∂(volume : Measure (Position d))
        ∂((volume : Measure (Velocity d)).prod sigma)
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      (lintegral_prod _ hF.aemeasurable).trans
        (lintegral_prod _ integratedPosition.aemeasurable)
    _ = ∫⁻ clocks : ℝ × ℝ, ∫⁻ v : Velocity d, ∫⁻ theta : S, ∫⁻ x : Position d,
        F ((clocks, (v, theta)), x) ∂(volume : Measure (Position d)) ∂sigma
        ∂(volume : Measure (Velocity d))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      apply lintegral_congr
      intro clocks
      exact lintegral_prod _
        (integratedPosition.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ clocks : ℝ × ℝ, ∫⁻ v : Velocity d, ∫⁻ x : Position d, ∫⁻ theta : S,
        F ((clocks, (v, theta)), x) ∂sigma ∂(volume : Measure (Position d))
        ∂(volume : Measure (Velocity d))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      apply lintegral_congr
      intro clocks
      apply lintegral_congr
      intro v
      exact lintegral_lintegral_swap (spherePosition clocks v).aemeasurable
    _ = ∫⁻ clocks : ℝ × ℝ, ∫⁻ terminal : PhasePoint d, ∫⁻ theta : S,
        F ((clocks, (terminal.2, theta)), terminal.1) ∂sigma
        ∂(volume : Measure (PhasePoint d))
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      apply lintegral_congr
      intro clocks
      exact (lintegral_prod_symm _
        (profile.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    _ = _ := lintegral_lintegral_swap profile.aemeasurable

/-- The ordered density integrates only the two signed clocks and the
two intrinsic native reference spheres. Its argument is initial phase
followed by terminal position/velocity phase, in native phase order. -/
def orderedBoundaryDensity {d : ℕ} (refF refG : CollisionNormal d)
    (D : Parameters refF refG × Position d → ℝ≥0∞)
    (boundary : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  ∫⁻ clocks : ℝ × ℝ,
    ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
        Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
      D ((boundary.1, clocks, boundary.2.2, theta), boundary.2.1)
      ∂(((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere).prod
        ((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere))
    ∂((volume : Measure ℝ).prod (volume : Measure ℝ))

/-- Every measurable joint density has a measurable ordered native
boundary density and the exact coefficient-one pairing with every
measurable nonnegative boundary test, including infinite values. -/
theorem measurable_orderedBoundaryDensity_and_pairing
    {d : ℕ} (refF refG : CollisionNormal d)
    {D : Parameters refF refG × Position d → ℝ≥0∞} (hD : Measurable D) :
    Measurable (orderedBoundaryDensity refF refG D) ∧
      ∀ H : PhasePoint d × PhasePoint d → ℝ≥0∞, Measurable H →
        (∫⁻ q, D q * H (q.1.1, (q.2, q.1.2.2.1))
          ∂((parameterMeasure refF refG).prod (volume : Measure (Position d)))) =
        ∫⁻ boundary, orderedBoundaryDensity refF refG D boundary * H boundary
          ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  let S := Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
    Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1
  let sigma : Measure S :=
    ((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere).prod
      ((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere)
  haveI : SFinite ((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere) :=
    inferInstance
  haveI : SFinite ((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere) :=
    inferInstance
  haveI : SFinite sigma := by
    dsimp only [sigma]
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have body : Measurable (fun q : ((PhasePoint d × PhasePoint d) × (ℝ × ℝ)) × S =>
      D ((q.1.1.1, q.1.2, q.1.1.2.2, q.2), q.1.1.2.1)) := hD.comp (by fun_prop)
  have innerProfile := body.lintegral_prod_right' (ν := sigma)
  have measurableDensity : Measurable (orderedBoundaryDensity refF refG D) :=
    innerProfile.lintegral_prod_right'
      (ν := (volume : Measure ℝ).prod (volume : Measure ℝ))
  refine ⟨measurableDensity, ?_⟩
  intro H hH
  let weighted := fun q : Parameters refF refG × Position d =>
    D q * H (q.1.1, (q.2, q.1.2.2.1))
  have measurableWeighted : Measurable weighted := hD.mul (hH.comp (by fun_prop))
  have integratedPosition := measurableWeighted.lintegral_prod_right'
    (ν := (volume : Measure (Position d)))
  calc
    _ = ∫⁻ initial : PhasePoint d, ∫⁻ rest : (ℝ × ℝ) × (Velocity d × S),
        ∫⁻ x : Position d, weighted ((initial, rest), x)
          ∂(volume : Measure (Position d))
          ∂(((volume : Measure ℝ).prod (volume : Measure ℝ)).prod
            ((volume : Measure (Velocity d)).prod sigma))
          ∂(volume : Measure (PhasePoint d)) :=
      (lintegral_prod _ measurableWeighted.aemeasurable).trans
        (lintegral_prod _ integratedPosition.aemeasurable)
    _ = ∫⁻ initial : PhasePoint d, ∫⁻ terminal : PhasePoint d,
        ∫⁻ clocks : ℝ × ℝ, ∫⁻ theta : S,
          D ((initial, clocks, terminal.2, theta), terminal.1) * H (initial, terminal)
          ∂sigma ∂((volume : Measure ℝ).prod (volume : Measure ℝ))
          ∂(volume : Measure (PhasePoint d)) ∂(volume : Measure (PhasePoint d)) := by
      apply lintegral_congr
      intro initial
      have sectionMeasurable : Measurable
          (fun q : ((ℝ × ℝ) × (Velocity d × S)) × Position d =>
            weighted ((initial, q.1), q.2)) := measurableWeighted.comp (by fun_prop)
      exact (lintegral_prod _ sectionMeasurable.aemeasurable).symm.trans
        (lintegral_clocks_velocity_sphere_position sigma sectionMeasurable)
    _ = ∫⁻ initial : PhasePoint d, ∫⁻ terminal : PhasePoint d,
        orderedBoundaryDensity refF refG D (initial, terminal) * H (initial, terminal)
        ∂(volume : Measure (PhasePoint d)) ∂(volume : Measure (PhasePoint d)) := by
      apply lintegral_congr
      intro initial
      apply lintegral_congr
      intro terminal
      have clocksProfile : Measurable (fun clocks : ℝ × ℝ =>
          ∫⁻ theta : S, D ((initial, clocks, terminal.2, theta), terminal.1) ∂sigma) :=
        innerProfile.comp (show Measurable (fun clocks : ℝ × ℝ =>
          ((initial, terminal), clocks)) from measurable_const.prodMk measurable_id)
      calc
        _ = ∫⁻ clocks : ℝ × ℝ,
            (∫⁻ theta : S, D ((initial, clocks, terminal.2, theta), terminal.1) ∂sigma) *
              H (initial, terminal)
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
          apply lintegral_congr
          intro clocks
          exact lintegral_mul_const (H (initial, terminal)) (hD.comp (by fun_prop))
        _ = _ := lintegral_mul_const (H (initial, terminal))
          clocksProfile
    _ = _ := (lintegral_prod _ (measurableDensity.mul hH).aemeasurable).symm

end

end Boltzmann.Molecule.NativeJointBoundaryReordering
