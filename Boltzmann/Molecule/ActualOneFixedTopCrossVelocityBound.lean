module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks
public import Boltzmann.HardSphere.PerpendicularVelocityVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Original cross-velocity gain at an actual fixed top


Locked Proposition9.2(1), the C cross pair in (9.14) and the perpendicular
relative-velocity case of (9.21), printed75--78. The original top0 is
fixed and the literal top0/bottom1 velocity gap is at most delta. The
SAME complete original measurable real Q is retained on the original
signed clock interval. No bottom-source identification is used.

The genuine terminal append reads the incoming bottom1 phase on its
actual distinct owner line. Under C angular reversal, the cross gap is
the perpendicular relative velocity. BOTH original top speed cutoffs
are required only on nonzero-Q support to bound the flux by 2R; there
is no independent restriction on the supplied fixed tuple. The native
perpendicular-cylinder theorem is uniform in its fixed velocity.

The original clock is -s. Haar negation retains the native volume of
the original interval, without substituting a different time domain.
The existing ordinary-volume box bound is exactly (2R)*(2delta)^(d-1),
not a normalized perpendicular-ball constant. Positive dimensions,
including d=1 and zero radii, remain literal; a later epsilon gain
requires d>=2. The collision sphere is unnormalized.

Finite native K and positive associated normalization DERIVE unscaled
source L1 and the signed bound at EVERY fixed tuple. No supplied source
law, readback, finite-source mass, L1 or ambient-AE trace is assumed.
Other pairs, logarithmic/own-norm consumers, unrestricted Delta and full
Proposition9.2/Section6 closure remain outside this elementary estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopCrossVelocityBound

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

private theorem negative_flux_le_speed_sum {d : ℕ}
    (v₁ v₂ : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖v₁‖ + ‖v₂‖ := by
  have inner_bound : |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ| ≤ ‖v₁ - v₂‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (v₁ - v₂) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
    (norm_sub_le v₁ v₂)

/-- Literal original C top0/bottom1 proximity gives the perpendicular
cylinder bound and actual source L1. Both speed bounds are used only on
nonzero support of the SAME original test, never as fixed-input premises. -/
theorem retainedFixedTop_bound_of_original_cross_velocity_support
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
    (B a b R delta : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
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
          (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (⟨0, by omega⟩ : Fin M.atomCount))).bottomEdgeAtSlot 1)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R) *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      (ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      B * (2 * R) * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (2 * R) * (2 * delta) ^ (d - 1) := by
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
      (input time omega velocity).1 (presentation.bottomEdgeAtSlot 1) =
        (outputFlip (forward time omega velocity)).2.2 :=
    congrArg Prod.snd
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
  have cross_norm (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ‖(fixed first).2 - (outputFlip (forward time omega velocity)).2.2.2‖ =
        ‖(anchor.2 - velocity) -
          ⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ := by
    have reversed : (outputFlip (forward time omega velocity)).2.2 =
        phaseFlip (definition73SerialOutput .C epsilon
          (time, (anchor, partner time omega velocity))).2 := by
      simp only [outputFlip, forward, phaseFlip, kindC, reverseOutput, reversePair]
    rw [reversed, relative_norm]
    have pairs := ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
      he anchor time omega velocity
    exact pairs.1.symm.trans pairs.2.1
  have clockMP : MeasurePreserving clock (volume : Measure ℝ) (volume : Measure ℝ) := by
    simpa only [clock, kindC] using Measure.measurePreserving_neg (volume : Measure ℝ)
  let window : Set ℝ := clock ⁻¹' Set.Icc a b
  have windowMeasurable : MeasurableSet window := measurableSet_Icc.preimage clockMP.measurable
  have windowVolume : volume window = volume (Set.Icc a b) :=
    clockMP.measure_preimage measurableSet_Icc.nullMeasurableSet
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ window ∧ anchor.2 ∈ Metric.closedBall 0 R ∧
        v₂ ∈ Metric.closedBall 0 R ∧
        ‖(anchor.2 - v₂) -
          ⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta := by
    have supported := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).2 -
        ((input time omega v₂).1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta at supported
    rw [time_read, first_read, second_read, bottom_read, cross_norm] at supported
    refine ⟨supported.1, ?_, ?_, supported.2.2.2⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, anchor, phaseFlip, kindC, norm_neg]
        using supported.2.1
    · simpa only [Metric.mem_closedBall, dist_zero_right, phaseFlip, kindC, partner, norm_neg]
        using supported.2.2.1
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let V : ℝ≥0∞ := ENNReal.ofReal (2 * R) *
    ENNReal.ofReal (2 * delta) ^ (d - 1)
  let region (omega : HardSphere.CollisionNormal d) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧
      ‖(anchor.2 - v₂) -
        ⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta}
  have region_measurable (omega : HardSphere.CollisionNormal d) :
      MeasurableSet (region omega) := by
    have perpendicular_continuous : Continuous (fun v₂ : Velocity d =>
        ‖(anchor.2 - v₂) -
          ⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖) := by
      fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le perpendicular_continuous.measurable measurable_const)
  have region_volume (omega : HardSphere.CollisionNormal d) :
      volume (region omega) ≤ V :=
    HardSphere.PerpendicularVelocityVolume.volume_perpendicular_velocity_le
      hd omega anchor.2 R delta hR hdelta
  let box (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ window then
      if v₂ ∈ region omega then C else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time omega v₂ := by
    by_cases nonzero : Q (input time omega v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₁, hv₂, close⟩ := original_support time omega v₂ nonzero
      have speed₁ : ‖anchor.2‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have speed₂ : ‖v₂‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪anchor.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖anchor.2‖ + ‖v₂‖ := negative_flux_le_speed_sum anchor.2 v₂ omega
          _ ≤ R + R := add_le_add speed₁ speed₂
          _ = 2 * R := (two_mul R).symm
      have member : v₂ ∈ region omega := ⟨speed₂, close⟩
      rw [show box time omega v₂ = C by
        simp only [box, ite_eq_left ht, ite_eq_left member]]
      calc
        _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega v₂)))
        _ = C := mul_comm _ _
  have velocity_integral (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, box time omega v₂ ∂volume) ≤
        if time ∈ window then C * V else 0 := by
    by_cases ht : time ∈ window
    · simp only [box, ite_eq_left ht]
      calc
        _ = C * volume (region omega) := by
          simpa only [Set.indicator_apply] using
            lintegral_indicator_const (μ := (volume : Measure (Velocity d)))
              (region_measurable omega) C
        _ ≤ C * V := mul_le_mul' le_rfl (region_volume omega)
    · simp only [box, ite_eq_right ht, lintegral_zero]
      exact le_rfl
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ * V
  have outer_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d,
        if time ∈ window then C * V else 0
        ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [lintegral_const_if, lintegral_const]
    calc
      _ = (C * V * HardSphere.collisionSphereMeasure d Set.univ) * volume window := by
        exact lintegral_if_mem_const (volume : Measure ℝ) window windowMeasurable
          (C * V * HardSphere.collisionSphereMeasure d Set.univ)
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
    rw [← outer_integral]
    apply lintegral_mono
    intro time
    apply lintegral_mono
    intro omega
    exact (lintegral_mono fun v₂ => pointwise time omega v₂).trans
      (velocity_integral time omega)
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have velocity_finite : V ≠ ∞ := by
    dsimp only [V]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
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
      simp only [K, C, V, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR),
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdelta)]
      ring

end


end Boltzmann.Molecule.ActualOneFixedTopCrossVelocityBound
