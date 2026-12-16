module

public import Boltzmann.Molecule.ActualTopCAngularVariables

/-!
# The actual reverse-C phase integral in original angular variables

This exposes the local unnormalized source step needed after the actual
top-C free raw source and first backward-pair expansion. The complete
test retains both original output phases and the original signed time.
The existing position/sphere law and three-sign substitution are reused.
The two private phase-integration proofs below reproduce the existing
private helpers in ActualOneFixedTopAngular, without their singleton
normalization: the parent molecule need not have one atom.
No new disintegration, mass-one premise or source identity is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCReverseAngular

open Classical MeasureTheory ProbabilityTheory
open CollisionJointReversal ActualTopCAngularVariables ActualNormalThreeAngularChart
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem lintegral_three_rotate
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (mu : Measure A) (nu : Measure B) (rho : Measure C)
    [SFinite mu] [SFinite nu] [SFinite rho]
    {F : A × (B × C) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, F (a, (b, c)) ∂rho ∂nu ∂mu) =
      ∫⁻ b, ∫⁻ c, ∫⁻ a, F (a, (b, c)) ∂mu ∂rho ∂nu := by
  have hright : Measurable (fun bc => ∫⁻ a, F (a, bc) ∂mu) :=
    hF.lintegral_prod_left'
  calc
    _ = ∫⁻ a, ∫⁻ bc, F (a, bc) ∂nu.prod rho ∂mu := by
      apply lintegral_congr
      intro a
      exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ bc, ∫⁻ a, F (a, bc) ∂mu ∂nu.prod rho :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := lintegral_prod _ hright.aemeasurable

private theorem lintegral_regularContact_fixedFirst_phase_sphere
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T (second, (time, definition73SerialOutput kind epsilon (time, (anchor, second))))
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let K : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d kind).comap
      (fun second => (epsilon, (anchor, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d kind) :=
    isSFiniteKernel_definition73RegularContactKernel d kind
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  let localIntegral := fun second : PhasePoint d =>
    ∫⁻ output, T (second, output) ∂definition73RegularContactKernel d kind
      (epsilon, (anchor, second))
  have hlocal : Measurable localIntegral := by
    have h := hT.lintegral_kernel_prod_right' (κ := K)
    simpa only [K, localIntegral, Kernel.comap_apply] using h
  let second := fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
    (anchor.1 + input.2.1 • (anchor.2 - input.1) - epsilon • (input.2.2 : Velocity d), input.1)
  let F := fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
    ENNReal.ofReal (-min (⟪anchor.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0) *
      T (second input, (input.2.1,
        definition73SerialOutput kind epsilon (input.2.1, (anchor, second input))))
  have hsecond : Measurable second := by dsimp only [second]; fun_prop
  have htime : Measurable
      (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) => input.2.1) :=
    measurable_fst.comp measurable_snd
  have hserial : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
      definition73SerialOutput kind epsilon (input.2.1, (anchor, second input))) :=
    (continuous_definition73SerialOutput kind epsilon).measurable.comp
      (htime.prodMk (measurable_const.prodMk hsecond))
  have hflux : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
      ENNReal.ofReal (-min (⟪anchor.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0)) := by
    fun_prop
  have hF : Measurable F := hflux.mul (hT.comp (hsecond.prodMk (htime.prodMk hserial)))
  have angular (velocity : Velocity d) :
      (∫⁻ position : Position d, localIntegral (position, velocity)) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
    exact FixedFirstPositionSurface.lintegral_regularContact_fixedFirst_position_sphere
      hd he kind anchor.1 anchor.2 velocity
      (hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  change (∫⁻ phase : PhasePoint d, localIntegral phase) =
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (velocity, (time, omega)) ∂volume ∂HardSphere.collisionSphereMeasure d
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Position d,
        localIntegral (position, velocity) := lintegral_prod_symm _ hlocal.aemeasurable
    _ = ∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_congr angular
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_three_rotate (volume : Measure (Velocity d))
        (volume : Measure ℝ) (HardSphere.collisionSphereMeasure d) hF)


/-- The genuine first reverse-C pair, integrated over its complementary
native phase, with the original PLUS-radius top partner, one original
incoming flux, full signed clock and genuine C output. -/
theorem lintegral_reverseContact_eq_original_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂reverseContactKernel d epsilon (anchor, second)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ theta, flux anchor theta *
          T (partner epsilon anchor theta,
            (theta.1, definition73SerialOutput .C epsilon
              (theta.1, (anchor, partner epsilon anchor theta))))
          ∂angularMeasure d := by
  let flip : PhasePoint d → PhasePoint d := fun p => (p.1, -p.2)
  have flipMP : MeasurePreserving flip
      (volume : Measure (PhasePoint d)) (volume : Measure (PhasePoint d)) := by
    have actual := (MeasurePreserving.id (volume : Measure (Position d))).prod
      (Measure.measurePreserving_neg (volume : Measure (Velocity d)))
    exact actual.congr (by dsimp only [flip]; fun_prop)
      (Filter.Eventually.of_forall fun p => rfl)
  let reflected : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ :=
    fun pair => T (flip pair.1, reverseOutput pair.2)
  have hreflected : Measurable reflected :=
    hT.comp ((flipMP.measurable.comp measurable_fst).prodMk
      (measurable_reverseOutput.comp measurable_snd))
  let K : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .C).comap
      (fun second => (epsilon, (flip anchor, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  let H : PhasePoint d → ℝ≥0∞ := fun second =>
    ∫⁻ output, reflected (second, output)
      ∂definition73RegularContactKernel d .C (epsilon, (flip anchor, second))
  have hH : Measurable H := by
    have actual := hreflected.lintegral_kernel_prod_right' (κ := K)
    simpa only [H, K, Kernel.comap_apply] using actual
  have pointwise (second : PhasePoint d) :
      (∫⁻ output, T (second, output)
        ∂reverseContactKernel d epsilon (anchor, second)) = H (flip second) := by
    have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
        T (second, output)) := hT.comp measurable_prodMk_left
    rw [reverseContactKernel_apply, lintegral_map htest measurable_reverseOutput]
    simp only [H, reflected, flip, reversePair, neg_neg, Prod.mk.eta]
  have forward := lintegral_regularContact_fixedFirst_phase_sphere hd he .C
    (flip anchor) hreflected
  calc
    _ = ∫⁻ second : PhasePoint d, H (flip second) := lintegral_congr pointwise
    _ = ∫⁻ second : PhasePoint d, H second := flipMP.lintegral_comp hH
    _ = _ := forward.trans
      (congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
        (lintegral_forward_eq_original epsilon anchor hT))

end

end Boltzmann.Molecule.ActualTopCReverseAngular

