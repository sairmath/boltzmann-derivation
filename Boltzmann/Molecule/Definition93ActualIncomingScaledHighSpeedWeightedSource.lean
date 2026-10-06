module

public import Boltzmann.Molecule.Definition93ActualIncomingScaledHighSpeedTimeVolume
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular

/-!
# The original incoming one-fixed source with scaled relative speed

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the incoming j=2 high-relative-speed branch following
(9.28), complete printed pages 78--79.

The existing normalized one-fixed-bottom angular formula integrates the
SAME measurable nonnegative original all-edge/time test. Literal bottom
seed and update readbacks retain the incoming phase for both C and O.
No atom kind, output-speed or large-axis support restriction is added.
The original relative-speed premise retains a positive comparison constant
kappa. Only the native near and shell contributions acquire that constant;
the far-time term, flux estimate and final sphere mass remain unchanged.

For each actual normal, support of the measurable weight is contained in
the original incoming second-contact event. Its outer-volume time bound
is uniform in that normal. Tonelli swaps time and normal ONLY for the
actual measurable weight integrated in velocity, never for an assumed
measurable existential event. The finite real bound B makes scalar
factorization of the event-volume lower integral valid.

The supplied fixed phase, seventh phase, original signed interval,
unnormalized sphere mass and original epsilon factor remain unchanged.
This is not a mixed-fixed two-atom cut identity, unrestricted Delta,
an ambient essential-bound transfer or full Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingScaledHighSpeedWeightedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_le_const_mul_of_support
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (event : Set X) (f : X → ℝ≥0∞) (c : ℝ≥0∞)
    (bound : ∀ x, f x ≤ c) (support : ∀ x, f x ≠ 0 → x ∈ event) :
    (∫⁻ x, f x ∂mu) ≤ c * mu event := by
  have contained : Function.support f ⊆ event := by
    intro x hx
    exact support x hx
  calc
    _ = ∫⁻ x in event, f x ∂mu :=
      (setLIntegral_eq_of_support_subset contained).symm
    _ ≤ ∫⁻ _x in event, c ∂mu := lintegral_mono bound
    _ = _ := setLIntegral_const event c

/-- The original incoming edge gives the scaled high-speed weighted-source
bound for either atom kind, at every supplied original fixed tuple. No
source law, integrability or measurable contact projection is assumed. -/
theorem lintegral_retainedFixedBottomKernel_incoming_high_speed_le
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (kappa : ℝ) (hkappa : 0 < kappa)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q)
    (B a b R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (speed_lower :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let first : FixedBottomEdge M :=
        ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
          (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
      epsilon ^ (1 - upsilon) ≤ kappa * ‖(fixed first).2 - z₇.2‖)
    (bound : ∀ state, Q state ≤ ENNReal.ofReal B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        state.2 atom ∈ Set.Icc a b ∧
        ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ t₂ : ℝ,
          ‖(state.1 (presentation.bottomEdgeAtSlot 1)).1 - z₇.1 +
            t₂ • ((state.1 (presentation.bottomEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed first
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      (ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B) *
        (ENNReal.ofReal (epsilon ^ upsilon) *
          (2 * ENNReal.ofReal kappa * V +
            4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
            C * volume (Set.Icc a b))) *
        HardSphere.collisionSphereMeasure d Set.univ := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let first : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  have secondNotFixed : presentation.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.bottomEdgeAtSlot_injective hpath ((fixed_shape _).mp member)
    norm_num at slots
  let secondEdge : ComplementBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 1,
      (bottom_shape _).mpr (Or.inr rfl)⟩, secondNotFixed⟩
  let z₁ := fixed first
  let seed := fun second : PhasePoint d =>
    definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => second))
  let second (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      PhasePoint d := (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :=
    presentation.updateAllEdgePhaseTimeState (seed (second time omega v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁, second time omega v₂)), time)
  let event (time : ℝ) (omega : HardSphere.CollisionNormal d) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
      ‖(second time omega v₂).1 - z₇.1 + t₂ • ((second time omega v₂).2 - z₇.2)‖ ≤ epsilon}
  let F (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) : ℝ≥0∞ :=
    ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) * Q (input time omega v₂)
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let H : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon) *
    (2 * ENNReal.ofReal kappa * V +
      4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C + C * volume (Set.Icc a b))
  have c_ne_top : c ≠ ∞ := by
    have literal : c = ENNReal.ofReal (B * (‖z₁.2‖ + R)) := by
      rw [ENNReal.ofReal_mul hB, mul_comm]
    rw [literal]
    exact ENNReal.ofReal_ne_top
  have second_seed (z : PhasePoint d) : (seed z).1 secondEdge.1.1 = z := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z))).1 secondEdge.1.1 = z
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z))
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 secondEdge.1.1 = second time omega v₂ := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d)
      (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ v₂ ∈ event time omega := by
    have original := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ‖((input time omega v₂).1 secondEdge.1.1).2‖ ≤ R ∧
      (∃ t₂ : ℝ, ‖((input time omega v₂).1 secondEdge.1.1).1 - z₇.1 +
        t₂ • (((input time omega v₂).1 secondEdge.1.1).2 - z₇.2)‖ ≤ epsilon) at original
    simpa only [time_read, second_read, second, event, Set.mem_setOf_eq] using original
  have hseed : Measurable seed :=
    measurable_definition73BottomSeed.comp
      ((bottomSplit d M).symm.measurable.comp
        (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id)))
  have hF : Measurable (fun p : (ℝ × HardSphere.CollisionNormal d) × Velocity d =>
      F p.1.1 p.1.2 p.2) := by
    have hsecond : Measurable (fun p : (ℝ × HardSphere.CollisionNormal d) × Velocity d =>
        second p.1.1 p.1.2 p.2) := by dsimp only [second]; fun_prop
    have htime : Measurable (fun p : (ℝ × HardSphere.CollisionNormal d) × Velocity d =>
        p.1.1) := measurable_fst.comp measurable_fst
    have houtput : Measurable (fun p : (ℝ × HardSphere.CollisionNormal d) × Velocity d =>
        definition73SerialOutput (M.atomKind atom) epsilon
          (p.1.1, (z₁, second p.1.1 p.1.2 p.2))) :=
      (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
        (htime.prodMk (measurable_const.prodMk hsecond))
    have hinput : Measurable (fun p : (ℝ × HardSphere.CollisionNormal d) × Velocity d =>
        input p.1.1 p.1.2 p.2) :=
      presentation.measurable_updateAllEdgePhaseTimeState.comp
        ((hseed.comp hsecond).prodMk (houtput.prodMk htime))
    have hflux : Measurable (fun p : (ℝ × HardSphere.CollisionNormal d) × Velocity d =>
        ENNReal.ofReal (-min (⟪z₁.2 - p.2, (p.1.2 : Velocity d)⟫_ℝ) 0)) := by fun_prop
    exact hflux.mul (hQ.comp hinput)
  have hG : Measurable (fun p : ℝ × HardSphere.CollisionNormal d =>
      ∫⁻ v₂ : Velocity d, F p.1 p.2 v₂) := hF.lintegral_prod_right'
  have event_bound (omega : HardSphere.CollisionNormal d) :
      (∫⁻ time in Set.Icc a b, volume (event time omega)) ≤ H := by
    exact ActualIncomingScaledHighSpeedTimeVolume.lintegral_volume_angular_incoming_contact_exists_le_power_log
      hd epsilon upsilon kappa he heOne hupsilon hkappa z₁ z₇ omega a b R hR speed_lower
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      F time omega v₂ ≤ c := by
    by_cases zero : Q (input time omega v₂) = 0
    · simp only [F, zero, mul_zero]
      exact bot_le
    · have speed : ‖v₂‖ ≤ R := (original_support time omega v₂ zero).2.1
      have inner_bound : |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| ≤ ‖z₁.2 - v₂‖ := by
        simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
          abs_real_inner_le_norm (z₁.2 - v₂) (omega : Velocity d)
      have flux : -min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖z₁.2‖ + R := by
        rw [← max_neg_neg, neg_zero]
        exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
          ((norm_sub_le _ _).trans (add_le_add le_rfl speed))
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal flux) (bound (input time omega v₂))
  have slice_bound (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, F time omega v₂) ≤ c * volume (event time omega) := by
    apply lintegral_le_const_mul_of_support volume (event time omega)
      (F time omega) c (pointwise time omega)
    intro v₂ nonzero
    have q_nonzero : Q (input time omega v₂) ≠ 0 := by
      intro zero
      apply nonzero
      simp only [F, zero, mul_zero]
    exact (original_support time omega v₂ q_nonzero).2
  have time_support (omega : HardSphere.CollisionNormal d) :
      Function.support (fun time => ∫⁻ v₂ : Velocity d, F time omega v₂) ⊆ Set.Icc a b := by
    intro time nonzero
    by_contra outside
    have vanishes (v₂ : Velocity d) : Q (input time omega v₂) = 0 := by
      by_contra q_nonzero
      exact outside (original_support time omega v₂ q_nonzero).1
    apply nonzero
    simp only [F, vanishes, mul_zero, lintegral_zero]
  have normal_bound (omega : HardSphere.CollisionNormal d) :
      (∫⁻ time : ℝ, ∫⁻ v₂ : Velocity d, F time omega v₂) ≤ c * H := by
    calc
      _ = ∫⁻ time in Set.Icc a b, ∫⁻ v₂ : Velocity d, F time omega v₂ :=
        (setLIntegral_eq_of_support_subset (time_support omega)).symm
      _ ≤ ∫⁻ time in Set.Icc a b, c * volume (event time omega) :=
        lintegral_mono fun time => slice_bound time omega
      _ = c * ∫⁻ time in Set.Icc a b, volume (event time omega) :=
        lintegral_const_mul' c _ c_ne_top
      _ ≤ c * H := mul_le_mul_right (event_bound omega) c
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
    (c * H) * HardSphere.collisionSphereMeasure d Set.univ
  rw [ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape he fixed hQ]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
    F time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  calc
    _ = ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ time : ℝ, ∫⁻ v₂ : Velocity d,
        F time omega v₂ ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d :=
      lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d, c * H
        ∂HardSphere.collisionSphereMeasure d := lintegral_mono normal_bound
    _ = _ := lintegral_const (c * H)

end

end Boltzmann.Molecule.ActualIncomingScaledHighSpeedWeightedSource
