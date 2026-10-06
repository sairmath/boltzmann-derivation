module

public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Boltzmann.Molecule.Definition73CollisionJointReversal

/-!
# Section 14: the actual backward pair angular formula for either atom kind

The local step of (14.14)--(14.16) keeps the original ordered top pair,
actual C reverse or O unchanged kernel, signed clock and arbitrary full
joint test. Native partner phase volume becomes time/sphere/velocity,
with exactly one radius power. This removes the singleton-molecule
restriction of the existing fixed-top angular wrapper; no kernel is defined
or replaced, and no whole-tree factorization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory CollisionJointReversal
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

/-- The genuine C/O backward pair law in native angular coordinates,
for every anchored top phase and the SAME measurable joint test. C keeps
its negative original clock explicitly; O keeps its original clock. -/
theorem section14_lintegral_backward_pair_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (topFirst : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    let phaseFlip := fun phase : PhasePoint d =>
      match kind with | .C => (phase.1, -phase.2) | .O => phase
    let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      match kind with | .C => reverseOutput output | .O => output
    let anchor := phaseFlip topFirst
    let backward : Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂backward (topFirst, second)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T (phaseFlip second,
              outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second))))
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  dsimp only
  let phaseFlip := fun phase : PhasePoint d =>
    match kind with | .C => (phase.1, -phase.2) | .O => phase
  let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
    match kind with | .C => reverseOutput output | .O => output
  let anchor := phaseFlip topFirst
  have phaseMP : MeasurePreserving phaseFlip
      (volume : Measure (PhasePoint d)) (volume : Measure (PhasePoint d)) := by
    cases hkind : kind with
    | C =>
      have phase : MeasurePreserving (fun phase : PhasePoint d => (phase.1, -phase.2)) := by
        have mp := (MeasurePreserving.id (volume : Measure (Position d))).prod
          (Measure.measurePreserving_neg (volume : Measure (Velocity d)))
        exact mp.congr (by fun_prop) (Filter.Eventually.of_forall fun phase => rfl)
      simpa only [phaseFlip, hkind] using phase
    | O =>
      simp only [phaseFlip, hkind]
      exact MeasurePreserving.id (volume : Measure (PhasePoint d))
  have houtput : Measurable outputFlip := by
    cases hkind : kind with
    | C => simpa only [outputFlip, hkind] using (measurable_reverseOutput (d := d))
    | O =>
      simp only [outputFlip, hkind]
      exact measurable_id
  let reflectedT := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    T (phaseFlip pair.1, outputFlip pair.2)
  have hreflectedT : Measurable reflectedT :=
    hT.comp ((phaseMP.measurable.comp measurable_fst).prodMk
      (houtput.comp measurable_snd))
  let K : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d kind).comap
      (fun second => (epsilon, (anchor, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d kind) :=
    isSFiniteKernel_definition73RegularContactKernel d kind
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  let H := fun second : PhasePoint d => ∫⁻ output, reflectedT (second, output)
    ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))
  have hH : Measurable H := by
    have h := hreflectedT.lintegral_kernel_prod_right' (κ := K)
    simpa only [H, K, Kernel.comap_apply] using h
  let backward : Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have localEq (second : PhasePoint d) :
      (∫⁻ output, T (second, output) ∂backward (topFirst, second)) = H (phaseFlip second) := by
    cases hkind : kind with
    | C =>
      have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          T (second, output)) := hT.comp measurable_prodMk_left
      simp only [backward, hkind]
      rw [reverseContactKernel_apply, lintegral_map htest measurable_reverseOutput]
      simp only [H, reflectedT, anchor, phaseFlip, outputFlip, hkind, reversePair, neg_neg,
        Prod.mk.eta]
    | O =>
      simp only [backward, H, reflectedT, anchor, phaseFlip, outputFlip, hkind,
        Kernel.comap_apply]
  calc
    _ = ∫⁻ second : PhasePoint d, H (phaseFlip second) := lintegral_congr localEq
    _ = ∫⁻ second : PhasePoint d, H second := phaseMP.lintegral_comp hH
    _ = _ := lintegral_regularContact_fixedFirst_phase_sphere hd he kind anchor hreflectedT

end

end Boltzmann.Molecule
