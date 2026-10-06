module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomSource
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomNormalization

/-!
# The normalized original one-fixed-bottom angular formula

Locked source: arXiv:2408.07818v3, Proposition 9.1(2),
equations (9.5) and (9.10)--(9.13), printed pages 75--77.
The existing retained-fixed-bottom source, with its original epsilon factor,
is integrated against the SAME measurable nonnegative test of the complete
original edge/time state. Its genuine remaining phase volume is separated
into position and velocity; the proved first-fixed sphere formula then
applies, and the actual three-star/one-atom normalization cancels the single
surface radius factor. Tonelli gives the printed time/normal/velocity order.

All integrals may be infinite. No source identity, scalar cancellation,
fiber integrability, support bound or replacement test is assumed. The
literal first fixed edge and inverse bottom-split seed are retained at
every parameter value. The exact four-edge shape excludes extra empty-edge
spectators. This is an identity for the existing regular retained source,
not unrestricted Delta, native cut composition or Proposition 6.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedBottomAngular

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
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

/-- Exact regular-source counterpart of (9.5), for EVERY original fixed
tuple and the SAME measurable original all-edge/time test. The original
associated epsilon factor is visible on the left, and the unnormalized
sphere measure and single incoming flux are visible on the right. -/
theorem lintegral_retainedFixedBottomKernel_normalized_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge,
      M.IsBottomEnd edge ↔
        edge = (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔
        edge = (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed first
    let seed := fun second : PhasePoint d =>
      definition73BottomSeed ((bottomSplit d M).symm
        (fixed, fun _ : ComplementBottomEdge M => second))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          Q ((presentations atom).updateAllEdgePhaseTimeState
            (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
            (definition73SerialOutput (M.atomKind atom) epsilon
              (time, (z₁,
                (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time))
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let first : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  let z₁ := fixed first
  let seed : PhasePoint d → Definition73AllEdgeRealAssociatedVariables d M :=
    fun second => definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => second))
  have hseed : Measurable seed :=
    measurable_definition73BottomSeed.comp
      ((bottomSplit d M).symm.measurable.comp
        (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id)))
  let test : PhasePoint d × Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
    fun pair => Q (presentation.updateAllEdgePhaseTimeState (seed pair.1) pair.2)
  have htest : Measurable test :=
    hQ.comp (presentation.measurable_updateAllEdgePhaseTimeState.comp
      ((hseed.comp measurable_fst).prodMk measurable_snd))
  let K : Kernel (PhasePoint d) (Definition73LocalPhaseTimeOutput d) :=
    (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)).comap
      (fun second => (epsilon, (z₁, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
  letI : IsSFiniteKernel K := by
    dsimp only [K]
    infer_instance
  let localIntegral : PhasePoint d → ℝ≥0∞ := fun second =>
    ∫⁻ output, test (second, output)
      ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
        (epsilon, (z₁, second))
  have hlocalIntegral : Measurable localIntegral := by
    have measurableKernelIntegral : Measurable
        (fun second => ∫⁻ output, test (second, output) ∂K second) :=
      htest.lintegral_kernel_prod_right' (κ := K)
    simpa only [K, Kernel.comap_apply, localIntegral] using measurableKernelIntegral
  let position : Velocity d × (ℝ × HardSphere.CollisionNormal d) → Velocity d :=
    fun input => z₁.1 + input.2.1 • (z₁.2 - input.1) -
      epsilon • (input.2.2 : Velocity d)
  let F : Velocity d × (ℝ × HardSphere.CollisionNormal d) → ℝ≥0∞ :=
    fun input =>
      ENNReal.ofReal (-min (⟪z₁.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0) *
        test ((position input, input.1),
          (definition73SerialOutput (M.atomKind atom) epsilon
            (input.2.1, (z₁, (position input, input.1))), input.2.1))
  have hposition : Measurable position := by
    dsimp only [position]
    fun_prop
  have hsecond : Measurable
      (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        (position input, input.1)) := hposition.prodMk measurable_fst
  have htime : Measurable
      (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) => input.2.1) :=
    measurable_fst.comp measurable_snd
  have hserial : Measurable
      (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        definition73SerialOutput (M.atomKind atom) epsilon
          (input.2.1, (z₁, (position input, input.1)))) :=
    (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
      (htime.prodMk (measurable_const.prodMk hsecond))
  have hflux : Measurable
      (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
        ENNReal.ofReal (-min (⟪z₁.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0)) := by
    fun_prop
  have hF : Measurable F :=
    hflux.mul (htest.comp (hsecond.prodMk (hserial.prodMk htime)))
  have source :
      (∫⁻ state, Q state
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ second : PhasePoint d, localIntegral second :=
    ActualOneFixedBottomSource.lintegral_retainedFixedBottomKernel_eq_local
      schedule hpath presentations one bottom_shape fixed_shape epsilon fixed hQ
  have phaseSplit : (∫⁻ second : PhasePoint d, localIntegral second) =
      ∫⁻ v₂ : Velocity d, ∫⁻ x₂ : Velocity d, localIntegral (x₂, v₂) := by
    change (∫⁻ second, localIntegral second
      ∂(volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) = _
    exact lintegral_prod_symm _ hlocalIntegral.aemeasurable
  have angular (v₂ : Velocity d) :
      (∫⁻ x₂ : Velocity d, localIntegral (x₂, v₂)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (v₂, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
    have hpositionTest : Measurable
        (fun pair : Velocity d × Definition73LocalPhaseTimeOutput d =>
          test ((pair.1, v₂), pair.2)) :=
      htest.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact FixedFirstPositionSurface.lintegral_phaseTimeRegularContact_fixedFirst_position_sphere
      hd he (M.atomKind atom) z₁.1 z₁.2 v₂ hpositionTest
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
    ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
      F (v₂, (time, omega)) ∂volume ∂HardSphere.collisionSphereMeasure d
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ v₂ : Velocity d, ∫⁻ x₂ : Velocity d, localIntegral (x₂, v₂) := by
      rw [source, phaseSplit]
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ v₂ : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            F (v₂, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
      apply congrArg (fun integral : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) * integral)
      exact lintegral_congr angular
    _ = (ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ENNReal.ofReal (epsilon ^ (d - 1))) *
        ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (v₂, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        F (v₂, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
      rw [ActualOneFixedBottomNormalization.ofReal_associatedEpsilonFactor_mul_surfaceScalar
        schedule presentations one hpath bottom_shape fixed_shape he, one_mul]
    _ = _ := lintegral_three_rotate (volume : Measure (Velocity d))
      (volume : Measure ℝ) (HardSphere.collisionSphereMeasure d) hF

end

end Boltzmann.Molecule.ActualOneFixedBottomAngular
