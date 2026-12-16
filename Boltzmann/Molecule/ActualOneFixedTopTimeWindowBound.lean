module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback

/-!
# A time-window estimate for the actual one-fixed-top source


Locked Proposition9.1(2), (9.5), and Proposition9.2(1), the first event
in (9.14), printed75--78. The SAME measurable real original raw test,
every supplied fixed-top tuple and the literal original top0/top1 speed
bounds are retained. The original signed atom clock lies in the supplied
closed window. Its angular parameter is reflected for C and unchanged
for O; native real measure preservation proves the SAME window volume.

The public terminal-append readback proves the two original top phases
and signed clock pointwise, before any support hypothesis is applied.
No speed condition is imposed separately on the supplied fixed tuple.
The normalized angular source identity gives the finite native majorant;
positivity of the actual associated factor then derives unscaled source
L1 and the signed normalized integral estimate. The sphere is not
normalized. There is no source-law, input L1, finite-source, ambient-AE
restriction, positive-window replacement or physical-fiber premise.
No other weak event, logarithmic corollary or full Proposition9.2 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopTimeWindowBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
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

/-- Original top-phase and signed-clock support yields a finite normalized
majorant and actual unscaled source L1, for BOTH C/O and every fixed tuple. -/
theorem retainedFixedTop_bound_of_original_time_support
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
    (B tstar delta R₁ R₂ : ℝ)
    (hB : 0 ≤ B) (hdelta : 0 ≤ delta) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈
        Set.Icc (tstar - delta) (tstar + delta) ∧
      (state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 ∈
          Metric.closedBall 0 R₁ ∧
      (state.1 ((presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R₂) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂) *
      volume (Set.Icc (tstar - delta) (tstar + delta)) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R₂)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
      Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        B * (R₁ + R₂) * (2 * delta) *
          (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (volume (Metric.closedBall (0 : Velocity d) R₂)).toReal := by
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
  have clockMP : MeasurePreserving clock (volume : Measure ℝ) (volume : Measure ℝ) := by
    cases hkind : kind with
    | C => simpa only [clock, hkind] using Measure.measurePreserving_neg (volume : Measure ℝ)
    | O =>
      simp only [clock, hkind]
      exact MeasurePreserving.id (volume : Measure ℝ)
  let window : Set ℝ := clock ⁻¹' Set.Icc (tstar - delta) (tstar + delta)
  have windowMeasurable : MeasurableSet window := measurableSet_Icc.preimage clockMP.measurable
  have windowVolume : volume window = volume (Set.Icc (tstar - delta) (tstar + delta)) :=
    clockMP.measure_preimage measurableSet_Icc.nullMeasurableSet
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (velocity : Velocity d) (nonzero : Q (input time omega velocity) ≠ 0) :
      time ∈ window ∧ ‖anchor.2‖ ≤ R₁ ∧ ‖velocity‖ ≤ R₂ := by
    have supported := support (input time omega velocity) nonzero
    change (input time omega velocity).2 atom ∈ Set.Icc (tstar - delta) (tstar + delta) ∧
      ((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 ∈
        Metric.closedBall 0 R₁ ∧
      ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2 ∈
        Metric.closedBall 0 R₂ at supported
    rw [time_read, first_read, second_read] at supported
    refine ⟨supported.1, ?_, ?_⟩
    · simpa only [anchor, phase_norm, Metric.mem_closedBall, dist_zero_right] using supported.2.1
    · simpa only [Metric.mem_closedBall, dist_zero_right, phase_norm, partner] using supported.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂)
  let box (time : ℝ) (velocity : Velocity d) : ℝ≥0∞ :=
    if time ∈ window then
      if velocity ∈ Metric.closedBall 0 R₂ then C else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega velocity)| ≤ box time velocity := by
    by_cases zero : Q (input time omega velocity) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, norm₁, norm₂⟩ := original_support time omega velocity zero
      have hv : velocity ∈ Metric.closedBall 0 R₂ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using norm₂
      have flux : -min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0 ≤ R₁ + R₂ :=
        (negative_flux_le_speed_sum anchor.2 velocity omega).trans (add_le_add norm₁ norm₂)
      rw [show box time velocity = C by simp only [box, ite_eq_left ht, ite_eq_left hv]]
      calc
        _ ≤ ENNReal.ofReal (R₁ + R₂) * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega velocity)))
        _ = C := mul_comm _ _
  let K : ℝ≥0∞ := C * volume (Set.Icc (tstar - delta) (tstar + delta)) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R₂)
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        box time velocity ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [box, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, lintegral_const]
    calc
      _ = (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
          HardSphere.collisionSphereMeasure d Set.univ) * volume window := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) window windowMeasurable
          (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
            HardSphere.collisionSphereMeasure d Set.univ)) using 1
      _ = K := by rw [windowVolume]; dsimp only [K]; ac_rfl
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
    rw [← box_integral]
    exact lintegral_mono fun time => lintegral_mono fun omega =>
      lintegral_mono fun velocity => pointwise time omega velocity
  have interval_finite : volume (Set.Icc (tstar - delta) (tstar + delta)) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have velocity_finite : volume (Metric.closedBall (0 : Velocity d) R₂) ≠ ∞ :=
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
  have interval_real :
      (volume (Set.Icc (tstar - delta) (tstar + delta))).toReal = 2 * delta := by
    rw [Real.volume_Icc]
    have width : tstar + delta - (tstar - delta) = 2 * delta := by ring
    rw [width, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hdelta)]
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
        ENNReal.toReal_ofReal (add_nonneg hR₁ hR₂), interval_real]

end

end Boltzmann.Molecule.ActualOneFixedTopTimeWindowBound
