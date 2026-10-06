module

public import Boltzmann.Molecule.Definition93ActualCOutputHalfAxisGain
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular

/-!
# The original C-output weighted source at the exact half-axis threshold

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the large-axis branch following (9.28), complete
printed pages 78--79.

The SAME measurable nonnegative original all-edge/time test is integrated
by the proved normalized one-fixed-bottom angular formula. Its support
uses the exact complementary threshold epsilon^(1-upsilon)/2 at the
original clock and supplied fixed phase. The incoming speed, selected
literal C-output speed and existential signed second contact are unchanged.
Actual bottom-seed/update/time readbacks supply the native joint event.

C923's half-axis estimate changes only the tube coefficient from eight to
sixteen; the ball term and unnormalized sphere-times-velocity measure stay
literal. Flux is bounded by norm(fixed incoming velocity)+R only on nonzero
Q support, without a separate fixed-speed assumption. The bound B can be
an arbitrary ENNReal, including infinity: the proof integrates a uniform
constant bound on the original interval, not a scalar times an unproved
measurable event-volume function.

Only the actual measurable angular integrand is used in product Tonelli.
No contact-projection measurability, source law, ambient-AE restriction,
integrability, time rescaling or cancellation is assumed. Mixed-fixed cut
(9.26), essential bounds, unrestricted Delta and full P9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOutputHalfAxisWeightedSource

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

/-- Either literal C output has the half-axis weighted bound at every
supplied fixed tuple. The arbitrary ENNReal test bound and original signed
interval are retained, without an event-measurability or source-law premise. -/
theorem lintegral_retainedFixedBottomKernel_C_output_half_axis_le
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (slot : Fin 2) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q)
    (B : ℝ≥0∞) (a b R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, Q state ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      let first : FixedBottomEdge M :=
        ⟨⟨presentation.bottomEdgeAtSlot 0,
          (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
      let z₁ := fixed first
      ∀ state, Q state ≠ 0 →
        state.2 atom ∈ Set.Icc a b ∧
        epsilon ^ (1 - upsilon) / 2 ≤
          ‖z₁.1 - z₇.1 + state.2 atom • (z₁.2 - z₇.2)‖ ∧
        ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ‖(state.1 (presentation.topEdgeAtSlot slot)).2‖ ≤ R ∧
        ∃ t₂ : ℝ,
          ‖(state.1 (presentation.topEdgeAtSlot slot)).1 - z₇.1 +
            t₂ • ((state.1 (presentation.topEdgeAtSlot slot)).2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed first
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      (ENNReal.ofReal (‖z₁.2‖ + R) * B) *
        (D * ENNReal.ofReal (epsilon ^ upsilon *
          ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
            (R + ‖z₇.2‖) * (2 * R) ^ (d - 1)))) * volume (Set.Icc a b) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have kind : M.atomKind atom = .C := hC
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
  let second (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)
  let input (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :=
    presentation.updateAllEdgePhaseTimeState (seed (second time w))
      (definition73SerialOutput (M.atomKind atom) epsilon (time, (z₁, second time w)), time)
  let phase (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :=
    definition73PhasePairAtSlot
      (definition73SerialOutput .C epsilon (time, (z₁, second time w))) slot
  let event (time : ℝ) : Set (HardSphere.CollisionNormal d × Velocity d) :=
    {w | ‖w.2‖ ≤ R ∧ ‖(phase time w).2‖ ≤ R ∧
      ∃ t₂ : ℝ, ‖(phase time w).1 - z₇.1 + t₂ • ((phase time w).2 - z₇.2)‖ ≤ epsilon}
  let mu := (HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))
  let F (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) : ℝ≥0∞ :=
    ENNReal.ofReal (-min (⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ) 0) * Q (input time w)
  let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * B
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  let H : ℝ≥0∞ := D * ENNReal.ofReal (epsilon ^ upsilon *
    ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
      (R + ‖z₇.2‖) * (2 * R) ^ (d - 1)))
  have second_seed (z : PhasePoint d) : (seed z).1 secondEdge.1.1 = z := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z))).1 secondEdge.1.1 = z
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z))
  have second_read (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :
      (input time w).1 secondEdge.1.1 = second time w := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have top_read (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :
      (input time w).1 (presentation.topEdgeAtSlot slot) = phase time w := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot slot) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath, kind]
  have time_read (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :
      (input time w).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d)
      (nonzero : Q (input time w) ≠ 0) :
      time ∈ Set.Icc a b ∧
      epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + time • (z₁.2 - z₇.2)‖ ∧
      w ∈ event time := by
    have original := support (input time w) nonzero
    change (input time w).2 atom ∈ Set.Icc a b ∧
      epsilon ^ (1 - upsilon) / 2 ≤
        ‖z₁.1 - z₇.1 + (input time w).2 atom • (z₁.2 - z₇.2)‖ ∧
      ‖((input time w).1 secondEdge.1.1).2‖ ≤ R ∧
      ‖((input time w).1 (presentation.topEdgeAtSlot slot)).2‖ ≤ R ∧
      (∃ t₂ : ℝ, ‖((input time w).1 (presentation.topEdgeAtSlot slot)).1 - z₇.1 +
        t₂ • (((input time w).1 (presentation.topEdgeAtSlot slot)).2 - z₇.2)‖ ≤ epsilon)
      at original
    simpa only [time_read, second_read, top_read, second, event, Set.mem_setOf_eq]
      using original
  have hseed : Measurable seed :=
    measurable_definition73BottomSeed.comp
      ((bottomSplit d M).symm.measurable.comp
        (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id)))
  have hF (time : ℝ) : Measurable (F time) := by
    have hsecond : Measurable (second time) := by dsimp only [second]; fun_prop
    have houtput : Measurable (fun w : HardSphere.CollisionNormal d × Velocity d =>
        definition73SerialOutput (M.atomKind atom) epsilon (time, (z₁, second time w))) :=
      (continuous_definition73SerialOutput (M.atomKind atom) epsilon).measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk hsecond))
    have hinput : Measurable (input time) :=
      presentation.measurable_updateAllEdgePhaseTimeState.comp
        ((hseed.comp hsecond).prodMk (houtput.prodMk measurable_const))
    have hflux : Measurable (fun w : HardSphere.CollisionNormal d × Velocity d =>
        ENNReal.ofReal (-min (⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ) 0)) := by fun_prop
    exact hflux.mul (hQ.comp hinput)
  have event_bound (time : ℝ)
      (axis : epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + time • (z₁.2 - z₇.2)‖) :
      mu (event time) ≤ H := by
    fin_cases slot
    · simpa [mu, event, phase, second, definition73PhasePairAtSlot, H, D] using
        ActualCOutputHalfAxisGain.volume_C_first_output_half_axis_le
          hd epsilon upsilon he heOne hupsilon z₁ z₇ time R hR axis
    · simpa [mu, event, phase, second, definition73PhasePairAtSlot, H, D] using
        ActualCOutputHalfAxisGain.volume_C_second_output_half_axis_le
          hd epsilon upsilon he heOne hupsilon z₁ z₇ time R hR axis
  have pointwise (time : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) : F time w ≤ c := by
    by_cases zero : Q (input time w) = 0
    · simp only [F, zero, mul_zero]
      exact bot_le
    · have speed : ‖w.2‖ ≤ R := (original_support time w zero).2.2.1
      have inner_bound : |⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ| ≤ ‖z₁.2 - w.2‖ := by
        simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
          abs_real_inner_le_norm (z₁.2 - w.2) (w.1 : Velocity d)
      have flux : -min (⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ) 0 ≤ ‖z₁.2‖ + R := by
        rw [← max_neg_neg, neg_zero]
        exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
          ((norm_sub_le _ _).trans (add_le_add le_rfl speed))
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal flux) (bound (input time w))
  have slice_bound (time : ℝ) :
      (∫⁻ w, F time w ∂mu) ≤ (Set.Icc a b).indicator (fun _ => c * H) time := by
    by_cases good : time ∈ Set.Icc a b ∧
        epsilon ^ (1 - upsilon) / 2 ≤ ‖z₁.1 - z₇.1 + time • (z₁.2 - z₇.2)‖
    · rw [Set.indicator_of_mem good.1]
      have supported (w : HardSphere.CollisionNormal d × Velocity d)
          (nonzero : F time w ≠ 0) : w ∈ event time := by
        have q_nonzero : Q (input time w) ≠ 0 := by
          intro zero
          apply nonzero
          simp only [F, zero, mul_zero]
        exact (original_support time w q_nonzero).2.2
      exact (lintegral_le_const_mul_of_support mu (event time) (F time) c
        (pointwise time) supported).trans (mul_le_mul_right (event_bound time good.2) c)
    · have vanishes (w : HardSphere.CollisionNormal d × Velocity d) : Q (input time w) = 0 := by
        by_contra nonzero
        have original := original_support time w nonzero
        exact good ⟨original.1, original.2.1⟩
      simp only [F, vanishes, mul_zero, lintegral_zero]
      exact bot_le
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
    (c * H) * volume (Set.Icc a b)
  rw [ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape he fixed hQ]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
    F time (omega, v₂) ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ w, F time w ∂mu := by
      apply lintegral_congr
      intro time
      exact (lintegral_prod (F time) (hF time).aemeasurable).symm
    _ ≤ ∫⁻ time : ℝ, (Set.Icc a b).indicator (fun _ => c * H) time :=
      lintegral_mono slice_bound
    _ = _ := lintegral_indicator_const measurableSet_Icc (c * H)

end

end Boltzmann.Molecule.ActualCOutputHalfAxisWeightedSource
