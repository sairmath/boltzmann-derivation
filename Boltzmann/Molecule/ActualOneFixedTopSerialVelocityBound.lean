module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Original serial-velocity gain at an actual fixed top


Locked Proposition9.2(1), the C serial pair in (9.14) and the normal
relative-velocity case of (9.21), printed75--78. The original top0 is
fixed, top1 has speed at most R, and the literal top0/bottom0 velocity
gap is at most delta. This pair is excluded for O and no O estimate is
asserted. The SAME complete original measurable real Q is retained.

The original incoming pair is read from the actual terminal append and
the updated distinct owner lines, without a bottom-shape premise. Under
the actual C angular reversal, both velocities change sign, and the
serial gap is exactly the absolute normal relative velocity. Thus the
native negative-part flux is at most delta on the original support.
The original clock is -s; Haar negation preserves the volume of its
literal signed interval. The remaining velocity lies in the native
radius-R ball, and the collision sphere remains unnormalized.

The explicit finite majorant proves normalized ENNReal domination,
genuine unscaled source L1, and the signed integral bound at EVERY fixed
tuple. There is no fixed-speed, source-finiteness, L1, readback, source-law
or ambient-AE restriction premise. Other pairs, own norms, unrestricted
Delta and full Proposition9.2/Section6 closure remain outside this result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopSerialVelocityBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open LiveLineJointReversal
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem lintegral_const_if
    {A : Type*} [MeasurableSpace A] (mu : Measure A)
    (p : Prop) [Decidable p] (f : A → ℝ≥0∞) :
    (∫⁻ x, if p then f x else 0 ∂mu) =
      if p then ∫⁻ x, f x ∂mu else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem lintegral_if_mem_const
    {A : Type*} [MeasurableSpace A] (mu : Measure A)
    (s : Set A) (hs : MeasurableSet s) (c : ℝ≥0∞) :
    (∫⁻ x, if x ∈ s then c else 0 ∂mu) = c * mu s := by
  simpa only [Set.indicator_apply] using lintegral_indicator_const (μ := mu) hs c

/-- Literal original C top0/bottom0 proximity controls the actual angular
flux at every fixed top, yielding a finite native-box bound and source L1. -/
theorem retainedFixedTop_bound_of_original_serial_velocity_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    (B a b delta R : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta) (_hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc a b ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 0)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      B * delta * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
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
  let clock := fun time : ℝ => match kind with | .C => -time | .O => time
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
      (input time omega velocity).1 (presentation.bottomEdgeAtSlot 0) =
        (outputFlip (forward time omega velocity)).2.1 :=
    congrArg Prod.fst
      (decodeIncoming (phaseFlip (partner time omega velocity))
        (outputFlip (forward time omega velocity)))
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).2 atom = clock time := by
    have read := congrArg Prod.snd
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
    change (input time omega velocity).2 atom =
      (outputFlip (forward time omega velocity)).1 at read
    rw [read]
    simp only [outputFlip, forward, clock, kindC, reverseOutput]
  have relative_norm (phase : PhasePoint d) :
      ‖(fixed first).2 - (phaseFlip phase).2‖ = ‖anchor.2 - phase.2‖ := by
    simp only [phaseFlip, anchor, kindC]
    rw [← norm_neg]
    congr 1
    abel
  have serial_norm (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ‖(fixed first).2 - (outputFlip (forward time omega velocity)).2.1.2‖ =
        |⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ| := by
    have reversed : (outputFlip (forward time omega velocity)).2.1 =
        phaseFlip (definition73SerialOutput .C epsilon
          (time, (anchor, partner time omega velocity))).1 := by
      simp only [outputFlip, forward, phaseFlip, kindC, reverseOutput, reversePair]
    rw [reversed, relative_norm]
    have pairs := ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
      he anchor time omega velocity
    exact pairs.2.2.1.symm.trans pairs.2.2.2.1
  have clockMP : MeasurePreserving clock (volume : Measure ℝ) (volume : Measure ℝ) := by
    simpa only [clock, kindC] using Measure.measurePreserving_neg (volume : Measure ℝ)
  let window : Set ℝ := clock ⁻¹' Set.Icc a b
  have windowMeasurable : MeasurableSet window := measurableSet_Icc.preimage clockMP.measurable
  have windowVolume : volume window = volume (Set.Icc a b) :=
    clockMP.measure_preimage measurableSet_Icc.nullMeasurableSet
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ window ∧ v₂ ∈ Metric.closedBall 0 R ∧
        |⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ| ≤ delta := by
    have supported := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).2 -
        ((input time omega v₂).1 (presentation.bottomEdgeAtSlot 0)).2‖ ≤ delta at supported
    rw [time_read, first_read, second_read, bottom_read, serial_norm] at supported
    refine ⟨supported.1, ?_, supported.2.2⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, phaseFlip, kindC, partner, norm_neg]
      using supported.2.1
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta
  let box (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ window then
      if v₂ ∈ Metric.closedBall 0 R then C else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time v₂ := by
    by_cases nonzero : Q (input time omega v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₂, close⟩ := original_support time omega v₂ nonzero
      have flux : -min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ delta := by
        rw [← max_neg_neg, neg_zero]
        exact (max_le (neg_le_abs _) (abs_nonneg _)).trans close
      rw [show box time v₂ = C by simp only [box, ite_eq_left ht, ite_eq_left hv₂]]
      calc
        _ ≤ ENNReal.ofReal delta * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega v₂)))
        _ = C := mul_comm _ _
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [box, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, lintegral_const]
    calc
      _ = (C * volume (Metric.closedBall (0 : Velocity d) R) *
          HardSphere.collisionSphereMeasure d Set.univ) * volume window := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) window
          windowMeasurable (C * volume (Metric.closedBall (0 : Velocity d) R) *
            HardSphere.collisionSphereMeasure d Set.univ)) using 1
      _ = K := by
        rw [windowVolume]
        dsimp only [K]
        ac_rfl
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
    rw [← box_integral]
    exact lintegral_mono fun time => lintegral_mono fun omega =>
      lintegral_mono fun v₂ => pointwise time omega v₂
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have velocity_finite : volume (Metric.closedBall (0 : Velocity d) R) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ := by
    dsimp only [K, C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top) interval_finite) (measure_ne_top _ _)) velocity_finite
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
  calc
    _ ≤ (ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed).toReal := signed_le
    _ ≤ K.toReal := ENNReal.toReal_mono K_finite lower_bound
    _ = _ := by
      simp only [K, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal hdelta]

end

end Boltzmann.Molecule.ActualOneFixedTopSerialVelocityBound
