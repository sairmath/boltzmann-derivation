module

public import Boltzmann.Molecule.Definition93ActualIncomingHalfAxisGain
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular

/-!
# The original incoming one-fixed source on a half-axis event

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the incoming j=2 half-axis branch following (9.28),
complete printed pages 78--79.

The SAME measurable nonnegative original all-edge/time test is integrated
by the existing normalized one-fixed-bottom angular formula. The axis
condition is imposed only on its support, using the ORIGINAL first
bottom phase and clock. Exact first/second bottom seed and update
readbacks identify that axis with the supplied fixed phase at actual
angular inputs. Outside the half-axis times the original test vanishes;
there is no universal half-axis or relative-speed hypothesis. The exact
half-threshold doubles the transverse radius coefficient to eight, without
changing the original contact set or epsilon normalization.

The incoming contact bound is uniform in the original normal and holds
for both C and O. No selected-output speed bound is used. The pointwise
bound B may be infinite: each actual slice is bounded by a constant
interval indicator, without extracting an infinite scalar from a lower
integral of a nonmeasurable event-volume function. No measurability of
the existential second-contact projection is assumed.

All fixed data, the original signed interval, sphere mass and epsilon
factor remain literal. This is not the mixed-fixed two-atom cutting
identity (9.26), an ambient essential-bound transfer, unrestricted Delta
or full Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingHalfAxisWeightedSource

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

/-- The original incoming phase satisfies the half-axis weighted-source
bound for either atom kind and every supplied fixed tuple. The axis is a
support condition on the original first bottom phase and original time. -/
theorem lintegral_retainedFixedBottomKernel_incoming_half_axis_le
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
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q)
    (B : ℝ≥0∞) (a b R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, Q state ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        state.2 atom ∈ Set.Icc a b ∧
        epsilon ^ (1 - upsilon) / 2 ≤
          ‖(state.1 (presentation.bottomEdgeAtSlot 0)).1 - z₇.1 +
            state.2 atom • ((state.1 (presentation.bottomEdgeAtSlot 0)).2 - z₇.2)‖ ∧
        ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ t₂ : ℝ,
          ‖(state.1 (presentation.bottomEdgeAtSlot 1)).1 - z₇.1 +
            t₂ • ((state.1 (presentation.bottomEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed first
    let H : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon *
      ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      (ENNReal.ofReal (‖z₁.2‖ + R) * B) * H * volume (Set.Icc a b) *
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
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * B
  let H : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon *
    ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)))
  have first_seed (z : PhasePoint d) : (seed z).1 first.1.1 = z₁ := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z))).1 first.1.1 = z₁
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.1 first) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z))
  have second_seed (z : PhasePoint d) : (seed z).1 secondEdge.1.1 = z := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z))).1 secondEdge.1.1 = z
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z))
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 first.1.1 = z₁ := by
    change presentation.updateOutgoingAllEdgePhase _ _ first.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ first.1.1 first.1.2]
    exact first_seed _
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
      time ∈ Set.Icc a b ∧
      epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + time • (z₁.2 - z₇.2)‖ ∧
      v₂ ∈ event time omega := by
    have original := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      epsilon ^ (1 - upsilon) / 2 ≤
        ‖((input time omega v₂).1 first.1.1).1 - z₇.1 +
          (input time omega v₂).2 atom • (((input time omega v₂).1 first.1.1).2 - z₇.2)‖ ∧
      ‖((input time omega v₂).1 secondEdge.1.1).2‖ ≤ R ∧
      (∃ t₂ : ℝ, ‖((input time omega v₂).1 secondEdge.1.1).1 - z₇.1 +
        t₂ • (((input time omega v₂).1 secondEdge.1.1).2 - z₇.2)‖ ≤ epsilon) at original
    simpa only [time_read, first_read, second_read, second, event, Set.mem_ofPred_eq]
      using original
  have event_bound (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (axis : epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + time • (z₁.2 - z₇.2)‖) :
      volume (event time omega) ≤ H :=
    ActualIncomingHalfAxisGain.volume_angular_incoming_half_axis_le
      hd epsilon upsilon he heOne hupsilon z₁ z₇ time omega R hR axis
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      F time omega v₂ ≤ c := by
    by_cases zero : Q (input time omega v₂) = 0
    · simp only [F, zero, mul_zero]
      exact bot_le
    · have speed : ‖v₂‖ ≤ R := (original_support time omega v₂ zero).2.2.1
      have inner_bound : |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| ≤ ‖z₁.2 - v₂‖ := by
        simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
          abs_real_inner_le_norm (z₁.2 - v₂) (omega : Velocity d)
      have flux : -min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖z₁.2‖ + R := by
        rw [← max_neg_neg, neg_zero]
        exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
          ((norm_sub_le _ _).trans (add_le_add le_rfl speed))
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal flux) (bound (input time omega v₂))
  have slice_bound (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, F time omega v₂) ≤
        (Set.Icc a b).indicator (fun _ => c * H) time := by
    by_cases good : time ∈ Set.Icc a b ∧
        epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + time • (z₁.2 - z₇.2)‖
    · rw [Set.indicator_of_mem good.1]
      have supported (v₂ : Velocity d) (nonzero : F time omega v₂ ≠ 0) :
          v₂ ∈ event time omega := by
        have q_nonzero : Q (input time omega v₂) ≠ 0 := by
          intro zero
          apply nonzero
          simp only [F, zero, mul_zero]
        exact (original_support time omega v₂ q_nonzero).2.2
      exact (lintegral_le_const_mul_of_support volume (event time omega)
        (F time omega) c (pointwise time omega) supported).trans
          (mul_le_mul_right (event_bound time omega good.2) c)
    · have vanishes (v₂ : Velocity d) : Q (input time omega v₂) = 0 := by
        by_contra nonzero
        have original := original_support time omega v₂ nonzero
        exact good ⟨original.1, original.2.1⟩
      simp only [F, vanishes, mul_zero, lintegral_zero]
      exact bot_le
  have angular_bound (time : ℝ) :
      (∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        F time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d) ≤
        (Set.Icc a b).indicator
          (fun _ => (c * H) * HardSphere.collisionSphereMeasure d Set.univ) time := by
    calc
      _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d,
          (Set.Icc a b).indicator (fun _ => c * H) time
          ∂HardSphere.collisionSphereMeasure d := lintegral_mono (slice_bound time)
      _ = _ := by
        rw [lintegral_const]
        by_cases member : time ∈ Set.Icc a b
        · simp only [Set.indicator_of_mem member]
        · simp only [Set.indicator_of_notMem member, zero_mul]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
    (c * H) * volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ
  rw [ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape he fixed hQ]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
    F time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  calc
    _ ≤ ∫⁻ time : ℝ, (Set.Icc a b).indicator
        (fun _ => (c * H) * HardSphere.collisionSphereMeasure d Set.univ) time :=
      lintegral_mono angular_bound
    _ = ((c * H) * HardSphere.collisionSphereMeasure d Set.univ) *
        volume (Set.Icc a b) :=
      lintegral_indicator_const measurableSet_Icc _
    _ = _ := by ac_rfl

end

end Boltzmann.Molecule.ActualIncomingHalfAxisWeightedSource
