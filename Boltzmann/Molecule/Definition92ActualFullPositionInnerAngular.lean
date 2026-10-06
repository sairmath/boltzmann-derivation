module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomAngular

/-!
# Original full-source angular slices with the first position innermost

Locked arXiv:2408.07818v3, (9.6) and the full-molecule
external-position case of Proposition 9.2(2), printed pages 75--78.
For each time and collision normal, nonnegative Tonelli puts the first
incoming position inside both velocity integrals. The literal original
bottom-pair seed, full star/time test, serial output and source remain.
Exactly one inverse epsilon power is retained. No integrability premise,
fixed-end retagging, physical indicator or ambient singular-AE transport
is introduced. This identity includes infinite integrals; position-volume
gain estimates are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullPositionInnerAngular

open Classical MeasureTheory
open ActualFullOneAtomSource
open scoped ENNReal InnerProductSpace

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
      lintegral_lintegral_swap (f := fun a bc => F (a, bc))
        (μ := mu) (ν := nu.prod rho) hF.aemeasurable
    _ = _ := lintegral_prod _ hright.aemeasurable

/-- The same original full one-atom angular functional can integrate its
first position last, for each time, normal and pair of incoming velocities.
No finite-integral, separated-test or altered-source hypothesis is used. -/
theorem fullRegularAssociatedLIntegral_eq_positionInner_angular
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
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d, ∫⁻ x₁ : Position d,
            ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
              Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
                ((presentations atom).updateAllEdgePhaseTimeState
                  (seedPair ((x₁, v₁),
                    (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
                  (definition73SerialOutput (M.atomKind atom) epsilon
                    (time, ((x₁, v₁),
                      (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time)))
          ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d := by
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
  rw [ActualFullOneAtomAngular.fullRegularAssociatedLIntegral_eq_angular
    hd schedule hpath hfull presentations one bottom_shape he hQ]
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * value)
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro omega
  let position : Position d × (Velocity d × Velocity d) → Position d :=
    fun input => input.1 + time • (input.2.1 - input.2.2) - epsilon • (omega : Velocity d)
  let F : Position d × (Velocity d × Velocity d) → ℝ≥0∞ :=
    fun input =>
      ENNReal.ofReal (-min (⟪input.2.1 - input.2.2, (omega : Velocity d)⟫_ℝ) 0) *
        test (((input.1, input.2.1), (position input, input.2.2)),
          (definition73SerialOutput (M.atomKind atom) epsilon
            (time, ((input.1, input.2.1), (position input, input.2.2))), time))
  have hposition : Measurable position := by
    dsimp only [position]
    fun_prop
  have hfirst : Measurable
      (fun input : Position d × (Velocity d × Velocity d) => (input.1, input.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hsecond : Measurable
      (fun input : Position d × (Velocity d × Velocity d) => (position input, input.2.2)) :=
    hposition.prodMk (measurable_snd.comp measurable_snd)
  have hserial : Measurable
      (fun input : Position d × (Velocity d × Velocity d) =>
        definition73SerialOutput (M.atomKind atom) epsilon
          (time, ((input.1, input.2.1), (position input, input.2.2)))) :=
    (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
      (measurable_const.prodMk (hfirst.prodMk hsecond))
  have hflux : Measurable
      (fun input : Position d × (Velocity d × Velocity d) =>
        ENNReal.ofReal (-min (⟪input.2.1 - input.2.2, (omega : Velocity d)⟫_ℝ) 0)) := by
    fun_prop
  have hF : Measurable F :=
    hflux.mul (htest.comp
      ((hfirst.prodMk hsecond).prodMk (hserial.prodMk measurable_const)))
  exact lintegral_three_rotate (volume : Measure (Position d))
    (volume : Measure (Velocity d)) (volume : Measure (Velocity d)) hF

end

end Boltzmann.Molecule.ActualFullPositionInnerAngular
