module

public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback

public import Boltzmann.Estimates.CollisionLocalizationIntegral

/-!
# Ordinary Three angular integration after the original flux absorption

Consumer: the normal Three factors in (14.28)/P6.1 after the genuine
original P9.8 velocity product is extracted. The input retains its
original signed clock, original two phases and EVERY fixed boundary.
The weighted amplitude cancels only the actual angular flux majorant;
partner Gaussian integration then costs a finite constant times the
original window width, with no logarithmic factor per normal Three.
This local estimate does not assert whole mixed fixed-spine composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ThreeTopAngularNormal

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

private theorem flux_le_weight {d : ℕ}
    (first second : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪first - second, (omega : Velocity d)⟫_ℝ) 0 ≤ 1 + ‖first - second‖ := by
  have inner : |⟪first - second, (omega : Velocity d)⟫_ℝ| ≤ ‖first - second‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (first - second) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact (max_le ((neg_le_abs _).trans inner) (norm_nonneg _)).trans (by linarith)

theorem retainedFixedTop_angular_gaussian_normal_bound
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
    (B tstar delta gamma : ℝ) (BNonnegative : 0 ≤ B) (gammaPositive : 0 < gamma)
    (bound : ∀ state, |Q state| *
      (1 + ‖(state.1 ((presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 - (state.1 ((presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖) ≤
        B * Real.exp (-gamma * ‖(state.1 ((presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖ ^ 2))
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) ∈ Set.Icc (tstar - delta) (tstar + delta)) :
    let K : ℝ≥0∞ := ENNReal.ofReal B *
      volume (Set.Icc (tstar - delta) (tstar + delta)) *
      Estimates.collisionLocalizationMass gamma d
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤ K ∧
      Integrable Q (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤ K.toReal := by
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
  have pair_norm (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 -
        ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖ =
        ‖anchor.2 - velocity‖ := by
    rw [first_read, second_read]
    cases hkind : kind with
    | C =>
        simp only [anchor, phaseFlip, hkind, partner]
        rw [show -(fixed first).2 - velocity = -((fixed first).2 - -velocity) by module,
          norm_neg]
    | O => simp only [anchor, phaseFlip, hkind, partner]
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (velocity : Velocity d) (nonzero : Q (input time omega velocity) ≠ 0) :
      time ∈ window := by
    have supported := support (input time omega velocity) nonzero
    change (input time omega velocity).2 atom ∈ _ at supported
    rwa [time_read] at supported
  have original_bound (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      |Q (input time omega velocity)| * (1 + ‖anchor.2 - velocity‖) ≤
        B * Real.exp (-gamma * ‖velocity‖ ^ 2) := by
    have weighted := bound (input time omega velocity)
    change |Q (input time omega velocity)| *
      (1 + ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 -
        ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖) ≤
      B * Real.exp (-gamma * ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖ ^ 2) at weighted
    rw [pair_norm, second_read, phase_norm] at weighted
    exact weighted
  let box (time : ℝ) (velocity : Velocity d) : ℝ≥0∞ :=
    if time ∈ window then ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega velocity)| ≤ box time velocity := by
    by_cases zero : Q (input time omega velocity) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · have ht := original_support time omega velocity zero
      simp only [box, ite_eq_left ht]
      have weighted := original_bound time omega velocity
      have realBound : (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          |Q (input time omega velocity)| ≤ B * Real.exp (-gamma * ‖velocity‖ ^ 2) := by
        calc
          _ ≤ (1 + ‖anchor.2 - velocity‖) * |Q (input time omega velocity)| :=
            mul_le_mul_of_nonneg_right (flux_le_weight _ _ _) (abs_nonneg _)
          _ = |Q (input time omega velocity)| * (1 + ‖anchor.2 - velocity‖) := mul_comm _ _
          _ ≤ _ := weighted
      rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (min_le_right _ _)), ← ENNReal.ofReal_mul BNonnegative]
      exact ENNReal.ofReal_le_ofReal realBound
  let K : ℝ≥0∞ := ENNReal.ofReal B *
    volume (Set.Icc (tstar - delta) (tstar + delta)) *
    Estimates.collisionLocalizationMass gamma d
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        box time velocity ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [box, lintegral_const_if, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
    change (∫⁻ time : ℝ, if time ∈ window then
      ENNReal.ofReal B * (Estimates.gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ) else 0) = K
    calc
      _ = (ENNReal.ofReal B * (Estimates.gaussianMass gamma d *
          HardSphere.collisionSphereMeasure d Set.univ)) * volume window := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) window windowMeasurable
          (ENNReal.ofReal B * (Estimates.gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ))) using 1
      _ = K := by
        rw [windowVolume]
        dsimp only [K, Estimates.collisionLocalizationMass]
        ac_rfl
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
  have intervalFinite : volume (Set.Icc (tstar - delta) (tstar + delta)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have K_finite : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top intervalFinite)
    (Estimates.collisionLocalizationMass_ne_top gammaPositive)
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

end

end Boltzmann.Molecule.Section14ThreeTopAngularNormal
