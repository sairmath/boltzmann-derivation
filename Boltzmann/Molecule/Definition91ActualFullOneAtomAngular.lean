module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomSource
public import Boltzmann.Molecule.Definition91ActualFullOneAtomNormalization
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# The original full one-atom source in the printed angular order

Locked source: arXiv:2408.07818v3, Proposition 9.1(3),
equation (9.6), printed pages 75--77. The original full source is used without
changing any fixed flag. Its actual bottom-pair chart supplies the original
seed and both original incoming phases. The first-fixed position/sphere
identity is applied locally, not to a different one-fixed molecule.

The four-star/one-atom prefactor and the single unnormalized surface scalar
leave exactly one inverse radius power. Joint nonnegative Tonelli retains
all infinite cases and gives the literal time/normal/position/velocity/velocity
order. The final theorem starts with the existing full associated functional
on its original star-phase/real-time carrier. Its SAME test is pulled through
the already proved singular source-measure chart, never an ambient AE bridge.

Fullness, positive dimension/radius and the exact singleton bottom shape are
explicit. Time/support restrictions stay inside Q. No physical indicator,
unrestricted Delta, independent native cut composition, finite-support bound,
or full Proposition 9.1/6.2 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOneAtomAngular

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource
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

/-- The actual original all-edge source, with its full-molecule factor,
has exactly the five printed integration variables and one inverse radius
power. The original test and serial output keep every phase and real time. -/
theorem lintegral_scheduledRegularJointMeasure_normalized_angular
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
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let seedPair := fun phases : PhasePoint d × PhasePoint d =>
      definition73BottomSeed ((bottomPairChart d hpath
        (presentations atom) bottom_shape).symm phases)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d,
            ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
              Q ((presentations atom).updateAllEdgePhaseTimeState
                (seedPair ((x₁, v₁),
                  (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
                (definition73SerialOutput (M.atomKind atom) epsilon
                  (time, ((x₁, v₁),
                    (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time))
          ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let chart := bottomPairChart d hpath presentation bottom_shape
  let seedPair : PhasePoint d × PhasePoint d →
      Definition73AllEdgeRealAssociatedVariables d M :=
    fun phases => definition73BottomSeed (chart.symm phases)
  have hseed : Measurable seedPair :=
    measurable_definition73BottomSeed.comp chart.symm.measurable
  let test : (PhasePoint d × PhasePoint d) × Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
    fun input => Q (presentation.updateAllEdgePhaseTimeState (seedPair input.1) input.2)
  have htest : Measurable test :=
    hQ.comp (presentation.measurable_updateAllEdgePhaseTimeState.comp
      ((hseed.comp measurable_fst).prodMk measurable_snd))
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let K : Kernel (PhasePoint d × PhasePoint d) (Definition73LocalPhaseTimeOutput d) :=
    (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)).comap
      (fun phases => (epsilon, phases)) (measurable_const.prodMk measurable_id)
  letI : IsSFiniteKernel (definition73PhaseTimeRegularContactKernel d (M.atomKind atom)) :=
    isSFiniteKernel_definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
  letI : IsSFiniteKernel K := by
    dsimp only [K]
    infer_instance
  let localIntegral : PhasePoint d × PhasePoint d → ℝ≥0∞ := fun phases =>
    ∫⁻ output, test (phases, output)
      ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom) (epsilon, phases)
  have hlocalIntegral : Measurable localIntegral := by
    have measurableKernelIntegral : Measurable
        (fun phases => ∫⁻ output, test (phases, output) ∂K phases) :=
      htest.lintegral_kernel_prod_right' (κ := K)
    simpa only [K, Kernel.comap_apply, localIntegral] using measurableKernelIntegral
  let position : (PhasePoint d × Velocity d) ×
      (ℝ × HardSphere.CollisionNormal d) → Position d :=
    fun input => input.1.1.1 + input.2.1 • (input.1.1.2 - input.1.2) -
      epsilon • (input.2.2 : Velocity d)
  let F : (PhasePoint d × Velocity d) ×
      (ℝ × HardSphere.CollisionNormal d) → ℝ≥0∞ :=
    fun input =>
      ENNReal.ofReal (-min (⟪input.1.1.2 - input.1.2,
        (input.2.2 : Velocity d)⟫_ℝ) 0) *
        test ((input.1.1, (position input, input.1.2)),
          (definition73SerialOutput (M.atomKind atom) epsilon
            (input.2.1, (input.1.1, (position input, input.1.2))), input.2.1))
  have hposition : Measurable position := by
    dsimp only [position]
    fun_prop
  have hfirst : Measurable
      (fun input : (PhasePoint d × Velocity d) × (ℝ × HardSphere.CollisionNormal d) =>
        input.1.1) := measurable_fst.comp measurable_fst
  have hsecond : Measurable
      (fun input : (PhasePoint d × Velocity d) × (ℝ × HardSphere.CollisionNormal d) =>
        (position input, input.1.2)) :=
    hposition.prodMk (measurable_snd.comp measurable_fst)
  have htime : Measurable
      (fun input : (PhasePoint d × Velocity d) × (ℝ × HardSphere.CollisionNormal d) =>
        input.2.1) := measurable_fst.comp measurable_snd
  have hserial : Measurable
      (fun input : (PhasePoint d × Velocity d) × (ℝ × HardSphere.CollisionNormal d) =>
        definition73SerialOutput (M.atomKind atom) epsilon
          (input.2.1, (input.1.1, (position input, input.1.2)))) :=
    (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
      (htime.prodMk (hfirst.prodMk hsecond))
  have hflux : Measurable
      (fun input : (PhasePoint d × Velocity d) × (ℝ × HardSphere.CollisionNormal d) =>
        ENNReal.ofReal (-min (⟪input.1.1.2 - input.1.2,
          (input.2.2 : Velocity d)⟫_ℝ) 0)) := by
    fun_prop
  have hF : Measurable F :=
    hflux.mul (htest.comp ((hfirst.prodMk hsecond).prodMk (hserial.prodMk htime)))
  let G : PhasePoint d × Velocity d → ℝ≥0∞ := fun phases =>
    ∫⁻ timeNormal, F (phases, timeNormal)
      ∂(volume : Measure ℝ).prod (HardSphere.collisionSphereMeasure d)
  have hG : Measurable G := hF.lintegral_prod_right'
  have G_eq (phases : PhasePoint d × Velocity d) :
      G phases = ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        F (phases, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
    lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable
  have source :
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, localIntegral (first, second) :=
    ActualFullOneAtomSource.lintegral_scheduledRegularJointMeasure_eq_local
      schedule hpath presentations one bottom_shape epsilon hQ
  have phaseSplit (first : PhasePoint d) :
      (∫⁻ second : PhasePoint d, localIntegral (first, second)) =
        ∫⁻ v₂ : Velocity d, ∫⁻ x₂ : Position d, localIntegral (first, (x₂, v₂)) := by
    change (∫⁻ second, localIntegral (first, second)
      ∂(volume : Measure (Position d)).prod (volume : Measure (Velocity d))) = _
    exact lintegral_prod_symm _ (hlocalIntegral.comp measurable_prodMk_left).aemeasurable
  have angular (first : PhasePoint d) (v₂ : Velocity d) :
      (∫⁻ x₂ : Position d, localIntegral (first, (x₂, v₂))) =
        ENNReal.ofReal (epsilon ^ (d - 1)) * G (first, v₂) := by
    have hpositionTest : Measurable
        (fun pair : Position d × Definition73LocalPhaseTimeOutput d =>
          test ((first, (pair.1, v₂)), pair.2)) :=
      htest.comp ((measurable_const.prodMk
        (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
    rw [G_eq]
    exact FixedFirstPositionSurface.lintegral_phaseTimeRegularContact_fixedFirst_position_sphere
      hd he (M.atomKind atom) first.1 first.2 v₂ hpositionTest
  have sourceAngular :
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ phases : PhasePoint d × Velocity d, G phases
          ∂(volume : Measure (PhasePoint d)).prod (volume : Measure (Velocity d)) := by
    calc
      _ = ∫⁻ first : PhasePoint d, ∫⁻ v₂ : Velocity d,
          ∫⁻ x₂ : Position d, localIntegral (first, (x₂, v₂)) := by
        rw [source]
        exact lintegral_congr phaseSplit
      _ = ∫⁻ first : PhasePoint d, ∫⁻ v₂ : Velocity d,
          ENNReal.ofReal (epsilon ^ (d - 1)) * G (first, v₂) := by
        apply lintegral_congr
        intro first
        exact lintegral_congr (angular first)
      _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ first : PhasePoint d, ∫⁻ v₂ : Velocity d, G (first, v₂) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := congrArg (fun integral : ℝ≥0∞ =>
        ENNReal.ofReal (epsilon ^ (d - 1)) * integral)
          (lintegral_prod _ hG.aemeasurable).symm
  have reordered :
      (∫⁻ phases : PhasePoint d × Velocity d, G phases
        ∂(volume : Measure (PhasePoint d)).prod (volume : Measure (Velocity d))) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d,
          F (((x₁, v₁), v₂), (time, omega))
        ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d := by
    calc
      _ = ∫⁻ phases : PhasePoint d × Velocity d,
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            F (phases, (time, omega)) ∂HardSphere.collisionSphereMeasure d ∂volume
          ∂(volume : Measure (PhasePoint d)).prod (volume : Measure (Velocity d)) :=
        lintegral_congr G_eq
      _ = ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          ∫⁻ phases : PhasePoint d × Velocity d, F (phases, (time, omega))
            ∂(volume : Measure (PhasePoint d)).prod (volume : Measure (Velocity d))
          ∂HardSphere.collisionSphereMeasure d :=
        lintegral_three_rotate
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (Velocity d)))
          (volume : Measure ℝ) (HardSphere.collisionSphereMeasure d) hF
      _ = _ := by
        apply lintegral_congr
        intro time
        apply lintegral_congr
        intro omega
        have hslice : Measurable (fun phases : PhasePoint d × Velocity d =>
            F (phases, (time, omega))) := hF.comp measurable_prodMk_right
        rw [lintegral_prod _ hslice.aemeasurable]
        have hinner : Measurable (fun first : PhasePoint d =>
            ∫⁻ v₂ : Velocity d, F ((first, v₂), (time, omega))) :=
          hslice.lintegral_prod_right'
        change (∫⁻ first, (∫⁻ v₂ : Velocity d, F ((first, v₂), (time, omega)))
          ∂(volume : Measure (Position d)).prod (volume : Measure (Velocity d))) = _
        exact lintegral_prod _ hinner.aemeasurable
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d,
          F (((x₁, v₁), v₂), (time, omega))
        ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d
  rw [sourceAngular, ← mul_assoc,
    ActualFullOneAtomNormalization.ofReal_associatedEpsilonFactor_mul_surfaceScalar
      schedule presentations one hpath hfull bottom_shape he, reordered]

/-- The literal full associated functional on its ORIGINAL star/time
carrier has the (9.6) angular form. The exact full-source chart transports
the SAME Q; the molecule's original fixed/free flags are never changed. -/
theorem fullRegularAssociatedLIntegral_eq_angular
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
          ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d,
            ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
              Q ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
                ((presentations atom).updateAllEdgePhaseTimeState
                  (seedPair ((x₁, v₁),
                    (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
                  (definition73SerialOutput (M.atomKind atom) epsilon
                    (time, ((x₁, v₁),
                      (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time)))
          ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let Qraw : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    fun state => Q (E.symm state)
  have hQraw : Measurable Qraw := hQ.comp E.symm.measurable
  have transported :
      (∫⁻ state, Qraw state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon := by
    rw [← schedule.definition73FullRegularAssociatedMeasure_map_allEdge
      hfull hpath presentations epsilon, lintegral_map_equiv Qraw E]
    apply lintegral_congr
    intro input
    exact congrArg Q (E.symm_apply_apply input)
  have raw := lintegral_scheduledRegularJointMeasure_normalized_angular
    hd schedule hpath hfull presentations one bottom_shape he hQraw
  rw [transported] at raw
  exact raw

end

end Boltzmann.Molecule.ActualFullOneAtomAngular
