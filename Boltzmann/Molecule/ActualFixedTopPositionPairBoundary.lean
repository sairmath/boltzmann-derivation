module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition92ActualAngularPositionTubeReadbacks
public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Boltzmann.HardSphere.AffineTimeSphereNullity

/-!
# Original pair-position boundaries on the actual fixed-top source


Locked Proposition9.1(2)/(9.5) and Proposition9.2, printed75--78. Both
atom kinds retain the original four edge readers and the genuine signed
clock: C uses the existing reverse output, O the existing overlap output.
Each position is affine in the angular time, with offset zero or minus
epsilon times the native unit normal. A pair displacement therefore starts
at norm zero or abs epsilon. At a strictly larger radius its time level is
null even when its slope is zero; no velocity-null exception is assumed.

Tonelli on the actual nonnegative angular integrand, including its native
flux, proves nullity at EVERY fixed tuple. The original positive epsilon
factor is cancelled only to infer zero mass. The existing fixed-top joint
disintegration then proves genuine scheduled-joint nullity and the frontier
result for the literal CLOSED near set. No source law, fullness, finite
mass, input L1, atom-kind restriction, legal-velocity or boundary premise is
added. Even equal original edges give an empty positive-radius level.
These are boundary facts, not yet weighted profile or physical-fiber laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000

namespace Boltzmann.Molecule.ActualFixedTopPositionPairBoundary

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open LiveLineJointReversal RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem lintegral_time_last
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

private theorem affine_pair_time_level_null
    {d : ℕ} (x c c' v v' : Position d) (r : ℝ) (inside : ‖c - c'‖ < r) :
    (volume : Measure ℝ)
      {t | ‖(x + c + t • v) - (x + c' + t • v')‖ = r} = 0 := by
  have same (t : ℝ) :
      (x + c + t • v) - (x + c' + t • v') = (c - c') + t • (v - v') := by
    module
  simpa only [same] using
    HardSphere.AffineTimeSphereNullity.volume_time_sphere_eq_zero_of_norm_lt
      (c - c') (v - v') r inside

/-- Every original incident pair has a null position-sphere level at each
actual fixed TOP0, provided the radius is larger than the contact diameter.
The same statement covers C and O without a relative-velocity exception. -/
theorem retainedFixedTopKernel_position_sphere_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : |epsilon| < r)
    (edge edge' : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)))
    (incident' : edge' ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)))
    (fixed : FixedTopPhase d M) :
    retainedFixedTopKernel schedule hpath presentations epsilon fixed
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 edge).1 - (state.1 edge').1‖ = r} = 0 := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let kind := M.atomKind atom
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun second : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => second)
  let phaseFlip := fun phase : PhasePoint d =>
    match kind with | .C => (phase.1, -phase.2) | .O => phase
  let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
    match kind with | .C => reverseOutput output | .O => output
  let anchor := phaseFlip (fixed first)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
  have outgoing (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      presentation.outgoingPhasePair (decode second output).1 = (fixed first, second) :=
    congrArg Prod.fst (terminalRawChart_append_output schedule hpath presentations index
      one.symm (backwardZeroHistory hpath
        (Function.update (Function.update (top second)
          owners.1 output.2.1) owners.2 output.2.2)) ((fixed first, second), output.1))
  have incoming (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      presentation.incomingPhasePair (decode second output).1 = output.2 := by
    have read := terminalRawChart_append_incoming schedule hpath presentations index
      one.symm (backwardZeroHistory hpath
        (Function.update (Function.update (top second)
          owners.1 output.2.1) owners.2 output.2.2)) ((fixed first, second), output.1)
    change presentation.incomingPhasePair (decode second output).1 =
      (schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2)) owners.1,
       schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2)) owners.2) at read
    rw [actualZeroLive_backwardZeroHistory] at read
    exact read.trans (update_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule hpath presentations index) (top second) output.2)
  have phasePosition (phase : PhasePoint d) : (phaseFlip phase).1 = phase.1 := by
    cases hkind : kind <;> simp only [phaseFlip, hkind]
  have outputPositions (output : ℝ × (PhasePoint d × PhasePoint d)) :
      (outputFlip output).2.1.1 = output.2.1.1 ∧
      (outputFlip output).2.2.1 = output.2.2.1 := by
    cases hkind : kind <;> constructor <;>
      simp only [outputFlip, hkind, reverseOutput, reversePair]
  have anchorPosition : anchor.1 = (fixed first).1 := phasePosition _
  let second := fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
    (anchor.1 + p.1 • (anchor.2 - p.2.2) - epsilon • (p.2.1 : Velocity d), p.2.2)
  let raw := fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
    decode (phaseFlip (second p))
      (outputFlip (p.1, definition73SerialOutput kind epsilon (p.1, (anchor, second p))))
  have top0 (p : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      ((raw p).1 (presentation.topEdgeAtSlot 0)).1 = anchor.1 := by
    have read := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.1)
      (outgoing (phaseFlip (second p))
        (outputFlip (p.1, definition73SerialOutput kind epsilon (p.1, (anchor, second p)))))
    exact read.trans anchorPosition.symm
  have top1 (p : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      ((raw p).1 (presentation.topEdgeAtSlot 1)).1 = (second p).1 := by
    exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.1)
      (outgoing (phaseFlip (second p))
        (outputFlip (p.1, definition73SerialOutput kind epsilon (p.1, (anchor, second p)))))).trans
      (phasePosition _)
  have bottom0 (p : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      ((raw p).1 (presentation.bottomEdgeAtSlot 0)).1 =
        (definition73SerialOutput kind epsilon (p.1, (anchor, second p))).1.1 := by
    exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.1)
      (incoming (phaseFlip (second p))
        (outputFlip (p.1, definition73SerialOutput kind epsilon (p.1, (anchor, second p)))))).trans
      (outputPositions _).1
  have bottom1 (p : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
      ((raw p).1 (presentation.bottomEdgeAtSlot 1)).1 =
        (definition73SerialOutput kind epsilon (p.1, (anchor, second p))).2.1 := by
    exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.1)
      (incoming (phaseFlip (second p))
        (outputFlip (p.1, definition73SerialOutput kind epsilon (p.1, (anchor, second p)))))).trans
      (outputPositions _).2
  have affine (omega : HardSphere.CollisionNormal d) (velocity : Velocity d)
      (i : M.Edge) (hi : i ∈ M.edgesAtAtom atom) :
      ∃ c v : Position d, (c = 0 ∨ c = -(epsilon • (omega : Velocity d))) ∧
        ∀ t : ℝ, ((raw (t, (omega, velocity))).1 i).1 = anchor.1 + c + t • v := by
    let U := anchor.2 - velocity
    let N := inner ℝ U (omega : Velocity d) • (omega : Velocity d)
    let W := U - N
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four presentation i hi with
      rfl | rfl | rfl | rfl
    · cases hkind : kind with
      | C =>
        refine ⟨0, N, Or.inl rfl, ?_⟩
        intro t
        rw [bottom0]
        simpa only [hkind, second, U, N, add_zero] using
          (ActualAngularPositionTubeReadbacks.serialOutput_C_angular_positions
            he anchor t omega velocity).1
      | O =>
        refine ⟨0, 0, Or.inl rfl, ?_⟩
        intro t
        simp only [bottom0, hkind, definition73SerialOutput, add_zero, smul_zero]
    · cases hkind : kind with
      | C =>
        refine ⟨-(epsilon • (omega : Velocity d)), W, Or.inr rfl, ?_⟩
        intro t
        have read : ((raw (t, (omega, velocity))).1 (presentation.bottomEdgeAtSlot 1)).1 =
            anchor.1 + t • W - epsilon • (omega : Velocity d) := by
          rw [bottom1]
          simpa only [hkind, second, W, U, N] using
            (ActualAngularPositionTubeReadbacks.serialOutput_C_angular_positions
              he anchor t omega velocity).2
        rw [read]
        module
      | O =>
        refine ⟨-(epsilon • (omega : Velocity d)), U, Or.inr rfl, ?_⟩
        intro t
        simp only [bottom1, hkind, definition73SerialOutput, second]
        dsimp only [U]
        module
    · refine ⟨0, 0, Or.inl rfl, ?_⟩
      intro t
      simp only [top0, add_zero, smul_zero]
    · refine ⟨-(epsilon • (omega : Velocity d)), U, Or.inr rfl, ?_⟩
      intro t
      rw [top1]
      dsimp only [second, U]
      module
  have timeNull (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (volume : Measure ℝ) {t |
        ‖((raw (t, (omega, velocity))).1 edge).1 -
          ((raw (t, (omega, velocity))).1 edge').1‖ = r} = 0 := by
    obtain ⟨c, v, hc, read⟩ := affine omega velocity edge incident
    obtain ⟨c', v', hc', read'⟩ := affine omega velocity edge' incident'
    have intercept : ‖c - c'‖ ≤ |epsilon| := by
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
        simp only [sub_self, norm_zero, sub_zero, zero_sub, norm_neg,
          norm_smul, Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one,
          le_refl, abs_nonneg]
    simpa only [read, read'] using
      affine_pair_time_level_null anchor.1 c c' v v' r (lt_of_le_of_lt intercept hr)
  let bad := {state : Definition73AllEdgeRealAssociatedVariables d M |
    ‖(state.1 edge).1 - (state.1 edge').1‖ = r}
  have hbad : MeasurableSet bad := measurableSet_eq_fun (by fun_prop) measurable_const
  let Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    bad.indicator (fun _ => 1)
  have hQ : Measurable Q := measurable_const.indicator hbad
  have htop : Measurable top := (topSplit hpath).symm.measurable.comp
    (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id))
  have hlines : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      Function.update (Function.update (top pair.1)
        owners.1 pair.2.2.1) owners.2 pair.2.2.2) := by fun_prop
  have hdecode : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      decode pair.1 pair.2) :=
    (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
        (((measurable_backwardZeroHistory (d := d) hpath).comp hlines).prodMk
          ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))))
  have hphase : Measurable phaseFlip := by
    cases hkind : kind <;> simp only [phaseFlip, hkind] <;> fun_prop
  have houtput : Measurable outputFlip := by
    cases hkind : kind with
    | C => simpa only [outputFlip, hkind] using (measurable_reverseOutput (d := d))
    | O =>
      simp only [outputFlip, hkind]
      exact measurable_id
  have hsecond : Measurable second := by dsimp only [second]; fun_prop
  have hserial : Measurable (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      definition73SerialOutput kind epsilon (p.1, (anchor, second p))) :=
    (continuous_definition73SerialOutput kind epsilon).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk hsecond))
  have hraw : Measurable raw :=
    hdecode.comp (f := fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
      (phaseFlip (second p), outputFlip
        (p.1, definition73SerialOutput kind epsilon (p.1, (anchor, second p)))))
      ((hphase.comp hsecond).prodMk
      (houtput.comp (measurable_fst.prodMk hserial)))
  let flux := fun p : HardSphere.CollisionNormal d × Velocity d =>
    ENNReal.ofReal (-min (inner ℝ (anchor.2 - p.2) (p.1 : Velocity d)) 0)
  let F := fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
    flux p.2 * Q (raw p)
  have hflux : Measurable flux := by dsimp only [flux]; fun_prop
  have hF : Measurable F := (hflux.comp measurable_snd).mul (hQ.comp hraw)
  have timeZero (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (∫⁻ t : ℝ, F (t, (omega, velocity))) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (timeNull omega velocity)] with t outside
    have notBad : raw (t, (omega, velocity)) ∉ bad := outside
    simp only [F, Q, Set.indicator_of_notMem notBad, mul_zero, Pi.zero_apply]
  have angularZero :
      (∫⁻ t : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (t, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d) = 0 := by
    rw [lintegral_time_last (volume : Measure ℝ) (HardSphere.collisionSphereMeasure d)
      (volume : Measure (Velocity d)) hF]
    simp only [timeZero, lintegral_zero]
  have angular := ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd schedule hpath presentations one top_shape fixed_shape he fixed hQ
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
        ∫⁻ t : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          F (t, (omega, velocity)) ∂volume ∂HardSphere.collisionSphereMeasure d at angular
  have factorNonzero : ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (zpow_pos he _)
  have zero := (mul_eq_zero.mp (angular.trans angularZero)).resolve_left factorNonzero
  change retainedFixedTopKernel schedule hpath presentations epsilon fixed bad = 0
  rw [← lintegral_indicator_one hbad]
  exact zero

/-- Actual scheduled regular joint nullity, reconstructed from every
retained fixed-top source rather than from an ambient two-edge trace. -/
theorem scheduledRegularJoint_position_sphere_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : |epsilon| < r)
    (edge edge' : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)))
    (incident' : edge' ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 edge).1 - (state.1 edge').1‖ = r} = 0 := by
  let bad := {state : Definition73AllEdgeRealAssociatedVariables d M |
    ‖(state.1 edge).1 - (state.1 edge').1‖ = r}
  have hbad : MeasurableSet bad := measurableSet_eq_fun (by fun_prop) measurable_const
  change schedule.definition73ScheduledRegularJointMeasure presentations epsilon bad = 0
  rw [← lintegral_indicator_one hbad]
  change (∫⁻ state, bad.indicator (fun _ => (1 : ℝ≥0∞)) state
    ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) = 0
  rw [lintegral_joint_eq_retainedFixedTop schedule hpath presentations hd he
    (F := bad.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hbad)]
  have each (fixed : FixedTopPhase d M) :
      (∫⁻ state, bad.indicator (fun _ => (1 : ℝ≥0∞)) state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) = 0 := by
    change (∫⁻ state, bad.indicator 1 state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) = 0
    rw [lintegral_indicator_one hbad]
    exact retainedFixedTopKernel_position_sphere_eq_zero hd schedule hpath presentations
      one top_shape fixed_shape he hr edge edge' incident incident' fixed
  simp only [each, lintegral_zero]

/-- The literal closed-near pair event has null frontier for the same
actual joint source. In particular no arbitrary Borel trace is inferred. -/
theorem scheduledRegularJoint_frontier_position_near_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) {r : ℝ} (hr : |epsilon| < r)
    (edge edge' : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)))
    (incident' : edge' ∈ M.edgesAtAtom (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))) :
    schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
      (frontier {state : Definition73AllEdgeRealAssociatedVariables d M |
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ r}) = 0 := by
  exact measure_mono_null (frontier_le_subset_eq (by fun_prop) continuous_const)
    (scheduledRegularJoint_position_sphere_eq_zero hd schedule hpath presentations
      one top_shape fixed_shape he hr edge edge' incident incident')

end

end Boltzmann.Molecule.ActualFixedTopPositionPairBoundary
