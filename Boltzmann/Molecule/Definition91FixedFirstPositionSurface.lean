module

public import Boltzmann.Molecule.Definition73RegularContactPositionSurface
public import Boltzmann.Molecule.Definition73LocalSwapCovariance
public import Boltzmann.HardSphere.SphereReflection

/-!
# The first-fixed position/sphere formula in the original serial order

Locked source: arXiv:2408.07818v3, Proposition 9.1(2),
equations (9.5) and (9.10)--(9.13), printed pages 75--77.
The existing position/surface formula fixes the second incoming phase and
integrates the first position. Here the first phase is fixed and the second
position is integrated, exactly as in the paper. The change uses the proved
simultaneous branch-swap covariance, then actual sphere-measure preservation
under normal negation. The original ordered serial output is restored.

The SAME measurable nonnegative test retains both the original second
position and the complete output. The sphere measure is not normalized;
its single epsilon^(d-1) factor and the single incoming negative-part flux
remain explicit. Either C/O kind is allowed. No new coarea theorem,
disintegration premise, contact-existence assumption, or fiber L1 premise
is introduced. This local formula does not identify a molecule source,
cancel its epsilon normalization, or prove a native cut-composition law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedFirstPositionSurface

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Fix the original first phase, integrate the original second position,
and retain the literal time-before-phase output and SAME joint observable.
The normal is oriented from the second input toward the first, as in (9.1). -/
theorem lintegral_regularContact_fixedFirst_position_sphere
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (a v₁ v₂ : Velocity d)
    {Q : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ x₂, ∫⁻ output, Q (x₂, output)
      ∂definition73RegularContactKernel d kind (epsilon, ((a, v₁), (x₂, v₂)))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ t : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
            Q (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d),
              (t, definition73SerialOutput kind epsilon
                (t, ((a, v₁),
                  (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))))
          ∂HardSphere.collisionSphereMeasure d := by
  let flippedQ : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ :=
    fun input => Q (input.1, definition73LocalTimePhaseBranchSwap d input.2)
  have hflippedQ : Measurable flippedQ :=
    hQ.comp (measurable_fst.prodMk
      ((definition73LocalTimePhaseBranchSwap d).measurable.comp measurable_snd))
  let F : ℝ → Velocity d → ℝ≥0∞ := fun t r =>
    ENNReal.ofReal (-min (⟪v₂ - v₁, r⟫_ℝ / epsilon) 0) *
      flippedQ (r - t • (v₂ - v₁) + a,
        (t, definition73SerialOutput kind epsilon
          (t, ((r - t • (v₂ - v₁) + a, v₂), (a, v₁)))))
  have hF (t : ℝ) : Measurable (F t) := by
    have hx : Measurable (fun r : Velocity d => r - t • (v₂ - v₁) + a) := by
      fun_prop
    have hpair : Measurable (fun r : Velocity d =>
        ((r - t • (v₂ - v₁) + a, v₂), (a, v₁))) :=
      (hx.prodMk measurable_const).prodMk measurable_const
    have hserial : Measurable (fun r : Velocity d =>
        definition73SerialOutput kind epsilon
          (t, ((r - t • (v₂ - v₁) + a, v₂), (a, v₁)))) :=
      (continuous_definition73SerialOutput kind epsilon).measurable.comp
        (measurable_const.prodMk hpair)
    have hflux : Measurable (fun r : Velocity d =>
        ENNReal.ofReal (-min (⟪v₂ - v₁, r⟫_ℝ / epsilon) 0)) := by
      fun_prop
    exact hflux.mul (hflippedQ.comp (hx.prodMk (measurable_const.prodMk hserial)))
  have hSphere (t : ℝ) : Measurable
      (fun omega : HardSphere.CollisionNormal d => F t (epsilon • (omega : Velocity d))) :=
    (hF t).comp (by fun_prop)
  have restored (t : ℝ) (omega : HardSphere.CollisionNormal d) :
      F t (epsilon • (HardSphere.collisionNormalNeg omega : Velocity d)) =
        ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          Q (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d),
            (t, definition73SerialOutput kind epsilon
              (t, ((a, v₁),
                (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))))) := by
    have difference : v₂ - v₁ = -(v₁ - v₂) := by module
    have position : epsilon • (-(omega : Velocity d)) - t • (v₂ - v₁) + a =
        a + t • (v₁ - v₂) - epsilon • (omega : Velocity d) := by module
    have flux : ⟪v₂ - v₁, epsilon • (-(omega : Velocity d))⟫_ℝ / epsilon =
        ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ := by
      rw [difference, smul_neg, inner_neg_neg, inner_smul_right]
      field_simp [ne_of_gt he]
    have serial (x : Velocity d) :
        Prod.swap (definition73SerialOutput kind epsilon (t, ((x, v₂), (a, v₁)))) =
          definition73SerialOutput kind epsilon (t, ((a, v₁), (x, v₂))) := by
      simpa only [Prod.swap] using
        (definition73SerialOutput_branchSwap kind epsilon (t, ((x, v₂), (a, v₁)))).symm
    change ENNReal.ofReal
        (-min (⟪v₂ - v₁, epsilon • (-(omega : Velocity d))⟫_ℝ / epsilon) 0) *
      Q (epsilon • (-(omega : Velocity d)) - t • (v₂ - v₁) + a,
        (t, Prod.swap (definition73SerialOutput kind epsilon
          (t, ((epsilon • (-(omega : Velocity d)) - t • (v₂ - v₁) + a, v₂),
            (a, v₁)))))) = _
    rw [flux, position, serial]
  calc
    _ = ∫⁻ x₂, ∫⁻ output, flippedQ (x₂, output)
        ∂definition73RegularContactKernel d kind (epsilon, ((x₂, v₂), (a, v₁))) := by
      apply lintegral_congr
      intro x₂
      have swapped :
          definition73RegularContactKernel d kind (epsilon, ((a, v₁), (x₂, v₂))) =
            (definition73RegularContactKernel d kind
              (epsilon, ((x₂, v₂), (a, v₁)))).map
                (definition73LocalTimePhaseBranchSwap d) := by
        simpa only [Prod.swap] using
          definition73RegularContactKernel_branchSwap kind epsilon ((x₂, v₂), (a, v₁))
      rw [swapped]
      exact lintegral_map_equiv (fun output => Q (x₂, output))
        (definition73LocalTimePhaseBranchSwap d)
    _ = ∫⁻ t : ℝ, ∫⁻ r, F t r ∂definition73RadialContactMeasure d epsilon :=
      lintegral_definition73RegularContactKernel_position_surface
        hd he kind a v₂ v₁ hflippedQ
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ omega : HardSphere.CollisionNormal d,
          F t (epsilon • (omega : Velocity d)) ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro t
      exact lintegral_definition73RadialContactMeasure epsilon (hF t)
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ omega : HardSphere.CollisionNormal d,
          F t (epsilon • (HardSphere.collisionNormalNeg omega : Velocity d))
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro t
      apply congrArg (fun integral : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * integral)
      exact (HardSphere.measurePreserving_collisionNormalNeg.lintegral_comp (hSphere t)).symm
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
            Q (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d),
              (t, definition73SerialOutput kind epsilon
                (t, ((a, v₁),
                  (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))))
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro t
      apply congrArg (fun integral : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * integral)
      exact lintegral_congr (restored t)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The same first-fixed sphere formula in the literal phase-before-time
carrier used by the actual raw-state update. No original position is lost
when the local output factors are exchanged. -/
theorem lintegral_phaseTimeRegularContact_fixedFirst_position_sphere
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (a v₁ v₂ : Velocity d)
    {Q : Velocity d × ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ x₂, ∫⁻ output, Q (x₂, output)
      ∂definition73PhaseTimeRegularContactKernel d kind
        (epsilon, ((a, v₁), (x₂, v₂)))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ t : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
            Q (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d),
              (definition73SerialOutput kind epsilon
                (t, ((a, v₁),
                  (a + t • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), t))
          ∂HardSphere.collisionSphereMeasure d := by
  let test : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ :=
    fun input => Q (input.1, (input.2.2, input.2.1))
  have htest : Measurable test := hQ.comp (by fun_prop)
  calc
    _ = ∫⁻ x₂, ∫⁻ output, test (x₂, output)
        ∂definition73RegularContactKernel d kind
          (epsilon, ((a, v₁), (x₂, v₂))) := by
      apply lintegral_congr
      intro x₂
      exact lintegral_definition73PhaseTimeRegularContactKernel kind
        (epsilon, ((a, v₁), (x₂, v₂))) (fun output => Q (x₂, output))
    _ = _ := lintegral_regularContact_fixedFirst_position_sphere
      hd he kind a v₁ v₂ htest

end

end Boltzmann.Molecule.FixedFirstPositionSurface
