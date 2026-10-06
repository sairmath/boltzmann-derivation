module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomAngular

/-!
# Original full-source angular slices at the first incoming phase

Locked source: arXiv:2408.07818v3, Proposition 9.1(3), equation (9.6),
and the first-phase integration used in Proposition 9.2(2), printed
pages 75--78. This is only a Tonelli reordering of the already proved
original full-source angular formula. The first incoming position and
velocity are outer variables, followed by time, the unnormalized collision
normal, and the second incoming velocity.

The same original molecule, bottom-pair seed, state update, and joint test
are retained. Exactly one inverse epsilon power remains. No end is retagged
as fixed, and no sliced source law, integrability, support, or bound is
assumed. Nonnegative Tonelli includes infinite integrals. This supplies a
literal first-phase slice identity, not a new gain estimate or full P9.2
closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullFirstPhaseAngularSlice

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem lintegral_two_blocks_swap
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (mu : Measure A) (nu : Measure B) (rho : Measure C) (sigma : Measure D)
    [SFinite mu] [SFinite nu] [SFinite rho] [SFinite sigma]
    {F : (A × B) × (C × D) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ c, ∫⁻ e, ∫⁻ a, ∫⁻ b, F ((a, b), (c, e))
      ∂nu ∂mu ∂sigma ∂rho) =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, ∫⁻ e, F ((a, b), (c, e))
        ∂sigma ∂rho ∂nu ∂mu := by
  have hleft : Measurable
      (fun ce => ∫⁻ ab, F (ab, ce) ∂mu.prod nu) :=
    hF.lintegral_prod_left'
  have hright : Measurable
      (fun ab => ∫⁻ ce, F (ab, ce) ∂rho.prod sigma) :=
    hF.lintegral_prod_right'
  calc
    _ = ∫⁻ ce, ∫⁻ ab, F (ab, ce) ∂mu.prod nu ∂rho.prod sigma := by
      rw [lintegral_prod _ hleft.aemeasurable]
      apply lintegral_congr
      intro c
      apply lintegral_congr
      intro e
      exact (lintegral_prod _ (hF.comp measurable_prodMk_right).aemeasurable).symm
    _ = ∫⁻ ab, ∫⁻ ce, F (ab, ce) ∂rho.prod sigma ∂mu.prod nu :=
      (lintegral_lintegral_swap
        (f := fun ab ce => F (ab, ce))
        (μ := mu.prod nu) (ν := rho.prod sigma) hF.aemeasurable).symm
    _ = _ := by
      rw [lintegral_prod _ hright.aemeasurable]
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro b
      exact lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable

/-- The original full one-atom associated functional equals its literal
first-incoming-phase angular slices. The same Q may depend jointly on every
original phase and time; no product-test or finite-integral premise is used. -/
theorem fullRegularAssociatedLIntegral_eq_firstPhase_angular
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let seedPair := fun phases : PhasePoint d × PhasePoint d =>
      definition73BottomSeed ((bottomPairChart d hpath
        (presentations atom) bottom_shape).symm phases)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon Q =
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
        ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
            ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
              Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
                ((presentations atom).updateAllEdgePhaseTimeState
                  (seedPair ((x₁, v₁),
                    (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
                  (definition73SerialOutput (M.atomKind atom) epsilon
                    (time, ((x₁, v₁),
                      (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time)))
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let chart := bottomPairChart d hpath presentation bottom_shape
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let seedPair : PhasePoint d × PhasePoint d →
      Definition73AllEdgeRealAssociatedVariables d M :=
    fun phases => definition73BottomSeed (chart.symm phases)
  have hseed : Measurable seedPair :=
    measurable_definition73BottomSeed.comp chart.symm.measurable
  let test : (PhasePoint d × PhasePoint d) × Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
    fun input => Q (E.symm
      (presentation.updateAllEdgePhaseTimeState (seedPair input.1) input.2))
  have htest : Measurable test :=
    (hQ.comp E.symm.measurable).comp
      (presentation.measurable_updateAllEdgePhaseTimeState.comp
        ((hseed.comp measurable_fst).prodMk measurable_snd))
  let position : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d →
      Position d := fun input =>
    input.1.1.1 + input.1.2.1 • (input.1.1.2 - input.2) -
      epsilon • (input.1.2.2 : Velocity d)
  let F : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d → ℝ≥0∞ :=
    fun input =>
      ENNReal.ofReal (-min (⟪input.1.1.2 - input.2,
        (input.1.2.2 : Velocity d)⟫_ℝ) 0) *
        test ((input.1.1, (position input, input.2)),
          (definition73SerialOutput (M.atomKind atom) epsilon
            (input.1.2.1, (input.1.1, (position input, input.2))), input.1.2.1))
  have hposition : Measurable position := by
    dsimp only [position]
    fun_prop
  have hfirst : Measurable
      (fun input : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d =>
        input.1.1) := measurable_fst.comp measurable_fst
  have hsecond : Measurable
      (fun input : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d =>
        (position input, input.2)) := hposition.prodMk measurable_snd
  have htime : Measurable
      (fun input : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d =>
        input.1.2.1) := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hserial : Measurable
      (fun input : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d =>
        definition73SerialOutput (M.atomKind atom) epsilon
          (input.1.2.1, (input.1.1, (position input, input.2)))) :=
    (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
      (htime.prodMk (hfirst.prodMk hsecond))
  have hflux : Measurable
      (fun input : (PhasePoint d × (ℝ × HardSphere.CollisionNormal d)) × Velocity d =>
        ENNReal.ofReal (-min (⟪input.1.1.2 - input.2,
          (input.1.2.2 : Velocity d)⟫_ℝ) 0)) := by
    fun_prop
  have hF : Measurable F :=
    hflux.mul (htest.comp ((hfirst.prodMk hsecond).prodMk (hserial.prodMk htime)))
  let G : PhasePoint d × (ℝ × HardSphere.CollisionNormal d) → ℝ≥0∞ :=
    fun input => ∫⁻ v₂ : Velocity d, F (input, v₂)
  have hG : Measurable G := hF.lintegral_prod_right'
  rw [ActualFullOneAtomAngular.fullRegularAssociatedLIntegral_eq_angular
    hd schedule hpath hfull presentations one bottom_shape he hQ]
  change ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
          G ((x₁, v₁), (time, omega))
        ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
    ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          G ((x₁, v₁), (time, omega))
        ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume
  exact congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * value)
    (lintegral_two_blocks_swap (volume : Measure (Position d))
      (volume : Measure (Velocity d)) (volume : Measure ℝ)
      (HardSphere.collisionSphereMeasure d) hG)

end

end Boltzmann.Molecule.ActualFullFirstPhaseAngularSlice
