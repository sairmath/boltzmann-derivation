module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition92ActualAngularPositionTubeReadbacks
public import Boltzmann.HardSphere.PositionTubeVelocitySlices
public import Boltzmann.HardSphere.SignedTimeSliceIntegral

/-!
# Original C cross-position proximity at an actual fixed top


Locked arXiv:2408.07818v3, (9.1), (9.5), and the position-pair
alternative of (9.14), with its signed-time argument on printed75--78.
The fixed original edge is TOP0, and the literal supported position gap
is TOP0/BOTTOM1. This is a C-only cross pair in physical dimension d>=2.

The SAME complete original measurable real Q is evaluated using the
actual fixed-top angular law. Terminal append and distinct live-owner
readbacks identify the original incoming slot1, without a bottom-shape
or supplied readback premise. C reversal changes velocities and the
clock but leaves positions unchanged. The actual angular position law
therefore places the perpendicular displacement in radius |epsilon|+rho.

Original TOP0/TOP1 speed bounds give flux at most 2R on Q's support.
The native perpendicular velocity tube and signed-time dyadic estimate
give the explicit finite K below, under |epsilon|+rho <= 2r.
The original interval [a,b] becomes [-b,-a], of exactly the same volume.
This proves normalized ENNReal domination, unscaled source L1, and the
signed K.toReal bound for every supplied original fixed tuple. No source
law, finite source, L1, fixed-speed, ambient-AE restriction, own-norm,
other-pair, unrestricted Delta, or full Proposition9.2 premise/claim is
introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopCrossPositionPairBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open LiveLineJointReversal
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

/-- Actual original C TOP0/BOTTOM1 proximity gives the native perpendicular
velocity-tube bound and source integrability at every fixed TOP0 tuple. -/
theorem retainedFixedTop_bound_of_original_C_cross_position_pair_support
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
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
    (hC : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho r : ℝ) (_hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 1)).1‖ ≤ rho) :
    let h : ℝ := |epsilon| + rho
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      (ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3))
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
  have hd : 0 < d := by omega
  let h : ℝ := |epsilon| + rho
  have hh : 0 ≤ h := add_nonneg (abs_nonneg _) hrho
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let kind := M.atomKind atom
  have kindC : kind = .C := hC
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
  have decodeIncoming (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) :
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
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 0) = fixed first :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.1)
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 1) =
        phaseFlip (partner time omega velocity) :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.2)
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
  have bottom_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.bottomEdgeAtSlot 1) =
        (outputFlip (forward time omega velocity)).2.2 :=
    congrArg Prod.snd
      (decodeIncoming (phaseFlip (partner time omega velocity))
        (outputFlip (forward time omega velocity)))
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).2 atom = -time := by
    have read := congrArg Prod.snd
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
    change (input time omega velocity).2 atom =
      (outputFlip (forward time omega velocity)).1 at read
    rw [read]
    simp only [outputFlip, forward, kindC, reverseOutput]
  have cross_tube (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d)
      (close : ‖(fixed first).1 - (outputFlip (forward time omega velocity)).2.2.1‖ ≤ rho) :
      ‖time • ((anchor.2 - velocity) -
        ⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h := by
    have original_close : ‖anchor.1 - (definition73SerialOutput .C epsilon
        (time, (anchor, partner time omega velocity))).2.1‖ ≤ rho := by
      simpa only [outputFlip, forward, phaseFlip, anchor, kindC, reverseOutput, reversePair]
        using close
    have reversed_close : ‖(definition73SerialOutput .C epsilon
        (time, (anchor, partner time omega velocity))).2.1 - anchor.1‖ ≤ rho :=
      (norm_sub_rev _ _).le.trans original_close
    have tube := (ActualAngularPositionTubeReadbacks.serialOutput_C_angular_external_position_tubes
      he anchor time omega velocity anchor.1 rho).2 reversed_close
    simpa only [sub_self, zero_add] using tube
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc (-b) (-a) ∧ ‖anchor.2‖ ≤ R ∧ ‖v₂‖ ≤ R ∧
        ‖time • ((anchor.2 - v₂) -
          ⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h := by
    have supported := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).1 -
        ((input time omega v₂).1 (presentation.bottomEdgeAtSlot 1)).1‖ ≤ rho at supported
    rw [time_read, first_read, second_read, bottom_read] at supported
    refine ⟨⟨by linarith [supported.1.2], by linarith [supported.1.1]⟩,
      ?_, ?_, cross_tube time omega v₂ supported.2.2.2⟩
    · simpa only [anchor, phaseFlip, kindC, norm_neg] using supported.2.1
    · simpa only [phaseFlip, kindC, partner, norm_neg] using supported.2.2.1
  have reflectedVolume : volume (Set.Icc (-b) (-a)) = volume (Set.Icc a b) := by
    rw [Real.volume_Icc, Real.volume_Icc]
    congr 1
    ring
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let sigma := HardSphere.collisionSphereMeasure d Set.univ
  let Aperp : ℝ≥0∞ := ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)
  let V : ℝ≥0∞ := C * sigma * volume (Metric.closedBall (0 : Velocity d) R)
  let A : ℝ≥0∞ := C * sigma * Aperp
  let region (time : ℝ) (omega : HardSphere.CollisionNormal d) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧
      ‖time • ((anchor.2 - v₂) -
        ⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h}
  have region_measurable (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      MeasurableSet (region time omega) := by
    have tube_continuous : Continuous (fun v₂ : Velocity d =>
        ‖time • ((anchor.2 - v₂) -
          ⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖) := by fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le tube_continuous.measurable measurable_const)
  have region_ball (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      volume (region time omega) ≤ volume (Metric.closedBall (0 : Velocity d) R) := by
    apply measure_mono
    intro v₂ member
    simpa only [Metric.mem_closedBall, dist_zero_right] using member.1
  have region_slice (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (away : r ≤ |time|) :
      volume (region time omega) ≤ Aperp * ENNReal.ofReal (h / |time|) := by
    have abspos : 0 < |time| := hr.trans_le away
    have time_ne : time ≠ 0 := abs_pos.mp abspos
    have deltaTwo : h / |time| ≤ 2 := by
      apply (div_le_iff₀ abspos).mpr
      exact hscale.trans (mul_le_mul_of_nonneg_left away (by norm_num))
    have width : ENNReal.ofReal (h / |time|) ≤ (2 : ℝ≥0∞) := by
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal deltaTwo
    have powers :
        (2 : ℝ≥0∞) ^ (d - 1) * (2 : ℝ≥0∞) ^ ((d - 1) - 1) =
          (2 : ℝ≥0∞) ^ (2 * d - 3) := by
      rw [← pow_add]
      congr 1
      omega
    have width_power :
        ENNReal.ofReal (h / |time|) ^ (d - 1) ≤
          (2 : ℝ≥0∞) ^ ((d - 1) - 1) * ENNReal.ofReal (h / |time|) := by
      calc
        _ = ENNReal.ofReal (h / |time|) ^ (((d - 1) - 1) + 1) :=
          congrArg (fun n : ℕ => ENNReal.ofReal (h / |time|) ^ n) (by omega)
        _ = ENNReal.ofReal (h / |time|) ^ ((d - 1) - 1) *
            ENNReal.ofReal (h / |time|) := pow_succ _ _
        _ ≤ _ := mul_le_mul' (pow_le_pow_left' width ((d - 1) - 1)) le_rfl
    calc
      _ ≤ ENNReal.ofReal (2 * R) *
          ENNReal.ofReal (2 * (h / |time|)) ^ (d - 1) := by
        simpa only [region, zero_add] using
          HardSphere.PositionTubeVelocitySlices.volume_perpendicular_position_tube_le
            hd omega anchor.2 0 time R h time_ne hR hh
      _ = ENNReal.ofReal (2 * R) *
          ((2 : ℝ≥0∞) ^ (d - 1) * ENNReal.ofReal (h / |time|) ^ (d - 1)) := by
        rw [ENNReal.ofReal_mul (p := 2) (q := h / |time|)
          (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow]
      _ ≤ ENNReal.ofReal (2 * R) * ((2 : ℝ≥0∞) ^ (d - 1) *
          ((2 : ℝ≥0∞) ^ ((d - 1) - 1) * ENNReal.ofReal (h / |time|))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl width_power)
      _ = (ENNReal.ofReal (2 * R) *
          ((2 : ℝ≥0∞) ^ (d - 1) * (2 : ℝ≥0∞) ^ ((d - 1) - 1))) *
            ENNReal.ofReal (h / |time|) := by ac_rfl
      _ = Aperp * ENNReal.ofReal (h / |time|) := by rw [powers]
  let f (time : ℝ) : ℝ≥0∞ :=
    ∫⁻ omega : HardSphere.CollisionNormal d, C * volume (region time omega)
      ∂HardSphere.collisionSphereMeasure d
  have near_bound (time : ℝ) (_near : |time| ≤ r) : f time ≤ V := by
    calc
      _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d,
          C * volume (Metric.closedBall (0 : Velocity d) R)
            ∂HardSphere.collisionSphereMeasure d :=
        lintegral_mono fun omega => mul_le_mul' le_rfl (region_ball time omega)
      _ = V := by
        rw [lintegral_const]
        dsimp only [V, sigma]
        ac_rfl
  have slice_bound (time : ℝ) (away : r ≤ |time|) :
      f time ≤ A * ENNReal.ofReal (h / |time|) := by
    calc
      _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d,
          C * (Aperp * ENNReal.ofReal (h / |time|))
            ∂HardSphere.collisionSphereMeasure d :=
        lintegral_mono fun omega => mul_le_mul' le_rfl (region_slice time omega away)
      _ = A * ENNReal.ofReal (h / |time|) := by
        rw [lintegral_const]
        dsimp only [A, sigma]
        ac_rfl
  let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
    ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
      (A * ENNReal.ofReal (4 * h)) +
    A * ENNReal.ofReal h * volume (Set.Icc a b)
  have time_bound : (∫⁻ time in Set.Icc (-b) (-a), f time) ≤ K := by
    have estimate := HardSphere.SignedTimeSliceIntegral.lintegral_le_logarithmic_signed_time_slices
      f (-b) (-a) r h hr hrOne hh V A near_bound slice_bound
    simpa only [reflectedVolume] using estimate
  let box (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc (-b) (-a) then if v₂ ∈ region time omega then C else 0 else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time omega v₂ := by
    by_cases zero : Q (input time omega v₂) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, speed₁, speed₂, tube⟩ := original_support time omega v₂ zero
      have flux : -min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖anchor.2‖ + ‖v₂‖ := negative_flux_le_speed_sum anchor.2 v₂ omega
          _ ≤ R + R := add_le_add speed₁ speed₂
          _ = 2 * R := (two_mul R).symm
      have member : v₂ ∈ region time omega := ⟨speed₂, tube⟩
      rw [show box time omega v₂ = C by simp only [box, ite_eq_left ht, ite_eq_left member]]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (ENNReal.ofReal_le_ofReal (bound (input time omega v₂)))).trans_eq (mul_comm _ _)
  have velocity_integral (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, box time omega v₂ ∂volume) =
        if time ∈ Set.Icc (-b) (-a) then C * volume (region time omega) else 0 := by
    by_cases ht : time ∈ Set.Icc (-b) (-a)
    · simp only [box, ite_eq_left ht]
      simpa only [Set.indicator_apply] using
        lintegral_indicator_const (μ := (volume : Measure (Velocity d)))
          (region_measurable time omega) C
    · simp only [box, ite_eq_right ht, lintegral_zero]
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      ∫⁻ time in Set.Icc (-b) (-a), f time := by
    calc
      _ = ∫⁻ time : ℝ, if time ∈ Set.Icc (-b) (-a) then f time else 0 := by
        simp_rw [velocity_integral]
        apply lintegral_congr
        intro time
        by_cases ht : time ∈ Set.Icc (-b) (-a)
        · simp only [ite_eq_left ht, f]
        · simp only [ite_eq_right ht, lintegral_zero]
      _ = _ := by
        simpa only [Set.indicator_apply] using
          lintegral_indicator (μ := (volume : Measure ℝ)) measurableSet_Icc f
  have lower_bound :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K := by
    rw [ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular hd schedule hpath
      presentations one top_shape fixed_shape he fixed hQ.abs.ennreal_ofReal]
    change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
      ENNReal.ofReal (-min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)|
      ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ K
    calc
      _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
        lintegral_mono fun time => lintegral_mono fun omega =>
          lintegral_mono fun v₂ => pointwise time omega v₂
      _ = ∫⁻ time in Set.Icc (-b) (-a), f time := box_integral
      _ ≤ K := time_bound
  have C_finite : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have sigma_finite : sigma ≠ ∞ := measure_ne_top _ _
  have Aperp_finite : Aperp ≠ ∞ := by
    dsimp only [Aperp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite)
      measure_closedBall_lt_top.ne
  have A_finite : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite) Aperp_finite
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

end Boltzmann.Molecule.ActualOneFixedTopCrossPositionPairBound
