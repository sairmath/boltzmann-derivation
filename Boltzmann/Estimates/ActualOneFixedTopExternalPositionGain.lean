module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition92ActualAngularPositionReadbacks
public import Boltzmann.HardSphere.PositionTubeVelocitySlices
public import Boltzmann.HardSphere.SignedTimeSliceIntegral
public import Boltzmann.Estimates.LinearVelocitySliceCoefficients

/-!
# Original second-top position tubes on the actual retained-top source


Locked Proposition 9.1(2), (9.5), and the spatial paragraph in the proof of
Proposition 9.2, printed pages 75--78. The SAME measurable original raw Q
and EVERY original fixed-top tuple are retained. On nonzero Q, the actual
top0/top1 velocities lie in the original R-ball and the literal top1
position is within rho of the external center. No speed condition is
imposed separately on the fixed tuple.

The exact normalized top angular source and terminal-append readback give
the full translated velocity tube. C has original clock -s and integrates
over [-b,-a]; O has original clock s and integrates over [a,b]. Both
intervals have the SAME native real volume as the original [a,b]. The
position is unaffected by the kind-dependent velocity reversal.

The existing actual velocity-ball slice bound, its linear coefficient,
and the constructed signed-time dyadic cover produce the same finite K
as the retained-bottom full-tube estimate. Zero time uses the original
velocity ball, and neither the fixed phase nor either spatial/time center
is bounded separately. The native sphere is not normalized.

Positive associated normalization and finite K DERIVE source L1 and the
signed bound. No source identity, transformed support, slice-volume law,
input L1, finite-source or ambient-AE trace is assumed. This is the single
top1 near-position branch for BOTH C/O, not all legal pairs, near/far
assembly, an own-norm/logarithmic corollary, or full Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopExternalPositionGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem negative_flux_le_speed_sum {d : ℕ}
    (v₁ v₂ : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖v₁‖ + ‖v₂‖ := by
  have inner_bound : |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ| ≤ ‖v₁ - v₂‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (v₁ - v₂) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
    (norm_sub_le v₁ v₂)

/-- Literal original top1 position support gives the finite signed-time
full-tube bound, unscaled source L1 and the signed normalized estimate. -/
theorem retainedFixedTop_bound_of_original_top_position_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho r : ℝ) (center : Position d)
    (_hB : 0 ≤ B) (_hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      (state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 ∈
          Metric.closedBall 0 R ∧
      (state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).1 - center‖ ≤ rho) :
    let h := |epsilon| + rho
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      (Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1))
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * h)) +
      A * ENNReal.ofReal h * volume (Set.Icc a b)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
      Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        K.toReal := by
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
  let clock := fun time : ℝ => match kind with | .C => -time | .O => time
  let lower := match kind with | .C => -b | .O => a
  let upper := match kind with | .C => -a | .O => b
  let anchor := phaseFlip (fixed first)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
  let partner := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let forward := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    (time, definition73SerialOutput kind epsilon (time, (anchor, partner time omega velocity)))
  let input := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    decode (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity))
  have decodeRead (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      (presentation.outgoingPhasePair (decode second output).1,
        (decode second output).2 atom) = ((fixed first, second), output.1) :=
    terminalRawChart_append_output schedule hpath presentations index one.symm
      (backwardZeroHistory hpath
        (Function.update (Function.update (top second)
          owners.1 output.2.1) owners.2 output.2.2))
      ((fixed first, second), output.1)
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 0) = fixed first :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.1)
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 1) =
        phaseFlip (partner time omega velocity) :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.2)
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).2 atom = clock time := by
    have read := congrArg Prod.snd
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
    change (input time omega velocity).2 atom =
      (outputFlip (forward time omega velocity)).1 at read
    rw [read]
    cases hkind : kind with
    | C => simp only [outputFlip, forward, clock, hkind, reverseOutput]
    | O => simp only [outputFlip, forward, clock, hkind]
  have phase_norm (phase : PhasePoint d) : ‖(phaseFlip phase).2‖ = ‖phase.2‖ := by
    cases hkind : kind
    · simp only [phaseFlip, hkind, norm_neg]
    · simp only [phaseFlip, hkind]
  have phase_position (phase : PhasePoint d) : (phaseFlip phase).1 = phase.1 := by
    cases hkind : kind <;> simp only [phaseFlip, hkind]
  have clock_mem (time : ℝ) : clock time ∈ Set.Icc a b ↔ time ∈ Set.Icc lower upper := by
    cases hkind : kind with
    | C =>
      simp only [clock, lower, upper, hkind, Set.mem_Icc]
      constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith
    | O => simp only [clock, lower, upper, hkind]
  have windowVolume : volume (Set.Icc lower upper) = volume (Set.Icc a b) := by
    have width : upper - lower = b - a := by
      cases hkind : kind <;> simp only [upper, lower, hkind]
      ring
    rw [Real.volume_Icc, Real.volume_Icc, width]
  let h := |epsilon| + rho
  have hh : 0 ≤ h := add_nonneg (abs_nonneg epsilon) hrho
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (velocity : Velocity d) (nonzero : Q (input time omega velocity) ≠ 0) :
      time ∈ Set.Icc lower upper ∧ ‖anchor.2‖ ≤ R ∧ ‖velocity‖ ≤ R ∧
        ‖(anchor.1 - center) + time • (anchor.2 - velocity)‖ ≤ h := by
    have supported := support (input time omega velocity) nonzero
    change (input time omega velocity).2 atom ∈ Set.Icc a b ∧
      ((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 ∈
        Metric.closedBall 0 R ∧
      ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2 ∈
        Metric.closedBall 0 R ∧
      ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).1 - center‖ ≤ rho
      at supported
    rw [time_read, first_read, second_read] at supported
    refine ⟨(clock_mem time).mp supported.1, ?_, ?_, ?_⟩
    · simpa only [anchor, phase_norm, Metric.mem_closedBall, dist_zero_right] using supported.2.1
    · simpa only [Metric.mem_closedBall, dist_zero_right, phase_norm, partner] using supported.2.2.1
    · have proximity : ‖(partner time omega velocity).1 - center‖ ≤ rho := by
        simpa only [phase_position] using supported.2.2.2
      exact ActualAngularPositionReadbacks.angular_external_position_drift_le
        kind epsilon anchor time omega velocity (partner time omega velocity)
        center rho (Or.inl rfl) proximity
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let sigma := HardSphere.collisionSphereMeasure d Set.univ
  let Afull : ℝ≥0∞ := Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)
  let V : ℝ≥0∞ := C * sigma * volume (Metric.closedBall (0 : Velocity d) R)
  let A : ℝ≥0∞ := C * sigma * Afull
  let region (time : ℝ) : Set (Velocity d) :=
    {velocity | ‖velocity‖ ≤ R ∧ ‖(anchor.1 - center) + time • (anchor.2 - velocity)‖ ≤ h}
  have region_measurable (time : ℝ) : MeasurableSet (region time) := by
    have tube_continuous : Continuous (fun velocity : Velocity d =>
        ‖(anchor.1 - center) + time • (anchor.2 - velocity)‖) := by fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le tube_continuous.measurable measurable_const)
  have region_ball (time : ℝ) :
      volume (region time) ≤ volume (Metric.closedBall (0 : Velocity d) R) := by
    apply measure_mono
    intro velocity member
    simpa only [Metric.mem_closedBall, dist_zero_right] using member.1
  have region_slice (time : ℝ) (away : r ≤ |time|) :
      volume (region time) ≤ Afull * ENNReal.ofReal (h / |time|) := by
    have abspos : 0 < |time| := hr.trans_le away
    have time_ne : time ≠ 0 := abs_pos.mp abspos
    have width_le : h / |time| ≤ 2 := by
      apply (div_le_iff₀ abspos).mpr
      exact hscale.trans (mul_le_mul_of_nonneg_left away (by norm_num))
    exact (HardSphere.PositionTubeVelocitySlices.volume_full_position_tube_le
      anchor.2 (anchor.1 - center) time R h time_ne).trans
      (Estimates.LinearVelocitySliceCoefficients.volume_closedBall_le_linear
        hd (0 : Velocity d) (h / |time|) (div_nonneg hh abspos.le) width_le)
  let f (time : ℝ) : ℝ≥0∞ := C * sigma * volume (region time)
  have near_bound (time : ℝ) (_near : |time| ≤ r) : f time ≤ V :=
    mul_le_mul' le_rfl (region_ball time)
  have slice_bound (time : ℝ) (away : r ≤ |time|) :
      f time ≤ A * ENNReal.ofReal (h / |time|) := by
    calc
      _ ≤ (C * sigma) * (Afull * ENNReal.ofReal (h / |time|)) :=
        mul_le_mul' le_rfl (region_slice time away)
      _ = _ := by dsimp only [A]; ac_rfl
  let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
    ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
      (A * ENNReal.ofReal (4 * h)) +
    A * ENNReal.ofReal h * volume (Set.Icc a b)
  have time_bound : (∫⁻ time in Set.Icc lower upper, f time) ≤ K := by
    have estimate := HardSphere.SignedTimeSliceIntegral.lintegral_le_logarithmic_signed_time_slices
      f lower upper r h hr hrOne hh V A near_bound slice_bound
    simpa only [windowVolume] using estimate
  let box (time : ℝ) (velocity : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc lower upper then if velocity ∈ region time then C else 0 else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega velocity)| ≤ box time velocity := by
    by_cases zero : Q (input time omega velocity) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, norm₁, norm₂, tube⟩ := original_support time omega velocity zero
      have flux : -min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖anchor.2‖ + ‖velocity‖ := negative_flux_le_speed_sum anchor.2 velocity omega
          _ ≤ R + R := add_le_add norm₁ norm₂
          _ = 2 * R := (two_mul R).symm
      have member : velocity ∈ region time := ⟨norm₂, tube⟩
      rw [show box time velocity = C by simp only [box, ite_eq_left ht, ite_eq_left member]]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (ENNReal.ofReal_le_ofReal (bound (input time omega velocity)))).trans_eq (mul_comm _ _)
  have velocity_integral (time : ℝ) :
      (∫⁻ velocity : Velocity d, box time velocity ∂volume) =
        if time ∈ Set.Icc lower upper then C * volume (region time) else 0 := by
    by_cases ht : time ∈ Set.Icc lower upper
    · simp only [box, ite_eq_left ht]
      simpa only [Set.indicator_apply] using
        lintegral_indicator_const (μ := (volume : Measure (Velocity d)))
          (region_measurable time) C
    · simp only [box, ite_eq_right ht, lintegral_zero]
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        box time velocity ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      ∫⁻ time in Set.Icc lower upper, f time := by
    calc
      _ = ∫⁻ time : ℝ, if time ∈ Set.Icc lower upper then f time else 0 := by
        simp_rw [velocity_integral]
        apply lintegral_congr
        intro time
        by_cases ht : time ∈ Set.Icc lower upper
        · simp only [ite_eq_left ht, lintegral_const]
          dsimp only [f, sigma]
          ac_rfl
        · simp only [ite_eq_right ht, lintegral_zero]
      _ = _ := by
        simpa only [Set.indicator_apply] using
          lintegral_indicator (μ := (volume : Measure ℝ)) measurableSet_Icc f
  have lower_bound :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K := by
    rw [ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
      hd schedule hpath presentations one top_shape fixed_shape he fixed hQ.abs.ennreal_ofReal]
    change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega velocity)|
      ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ K
    calc
      _ ≤ ∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          box time velocity ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
        lintegral_mono fun time => lintegral_mono fun omega =>
          lintegral_mono fun velocity => pointwise time omega velocity
      _ = ∫⁻ time in Set.Icc lower upper, f time := box_integral
      _ ≤ K := time_bound
  have C_finite : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have sigma_finite : sigma ≠ ∞ := measure_ne_top _ _
  have Afull_finite : Afull ≠ ∞ := by
    dsimp only [Afull, Estimates.euclideanBallVolumeConstant]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (by norm_num))
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite)
      measure_closedBall_lt_top.ne
  have A_finite : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite) Afull_finite
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have K_finite : K ≠ ∞ := by
    dsimp only [K]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top V_finite ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)
        interval_finite⟩
  have normalized_finite := lt_of_le_of_lt lower_bound (lt_top_iff_ne_top.mpr K_finite)
  have factor_positive : 0 < definition73AssociatedEpsilonFactor d M epsilon := zpow_pos he _
  have factor_nonzero : ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr factor_positive
  have raw_finite : (∫⁻ state, ENNReal.ofReal |Q state|
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalized_finite.ne factor_nonzero
  have actual_integrable : Integrable Q
      (retainedFixedTopKernel schedule hpath presentations epsilon fixed) := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using raw_finite
  refine ⟨lower_bound, actual_integrable, ?_⟩
  have signed_le :
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed).toReal := by
    rw [abs_mul, abs_of_pos factor_positive, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal factor_positive.le]
    apply mul_le_mul_of_nonneg_left _ factor_positive.le
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_lintegral_norm
        (μ := retainedFixedTopKernel schedule hpath presentations epsilon fixed) Q)
  exact signed_le.trans (ENNReal.toReal_mono K_finite lower_bound)

end

end Boltzmann.Molecule.ActualOneFixedTopExternalPositionGain
