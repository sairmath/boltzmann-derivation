module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition92AngularPositionPairConstraints
public import Boltzmann.HardSphere.PositionTubeVelocitySlices
public import Boltzmann.HardSphere.SignedTimeSliceIntegral
public import Boltzmann.Estimates.LinearVelocitySliceCoefficients

/-!
# Actual outgoing-position-pair support on the retained source

Locked arXiv:2408.07818v3, original (9.1)/(9.5)
and the position-pair case of Proposition 9.2, printed pages 75--78.

The two supported positions are the literal original top slots zero and
one. Both C and O are allowed. Their actual ordered angular outputs give
abs(time)*norm(v1-v2) <= abs(epsilon)+rho by the existing pair readbacks;
for C this uses the proved reflection norm identity, not an assumed
collision equation on arbitrary all-edge states.

Every original fixed tuple and the SAME all-edge/time measurable Q are
retained. Both incoming speed bounds are used only on nonzero Q to bound
the actual flux by 2R. The resulting velocity region is the genuine full
tube norm(time*(v1-v2)) <= abs(epsilon)+rho inside the original R-ball.
Its existing volume estimate and bounded-width linear coefficient give
exactly the bottom-position K, with no extra factor or inverse epsilon.

The constructed signed-time cover keeps zero in the near region and
retains negative times and the original interval's arbitrary location.
Finite normalized lower norm and the strictly positive original epsilon
factor yield genuine unscaled source L1 and the signed K.toReal bound.
No source law, ambient-AE restriction, test replacement, universal fixed
speed, slice-volume premise or integrability premise is supplied.
Other fixed orientations, unrestricted Delta and full P9.2 are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOutgoingPositionPairBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration ActualOneFixedBottomAngular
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

/-- Literal original outgoing-pair position support gives the full-tube
norm bound, genuine unscaled source L1 and signed bound for the SAME Q,
at every original fixed tuple and for either actual atom kind. -/
theorem retainedFixedBottom_bound_of_original_outgoing_position_pair_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho r : ℝ)
    (_hB : 0 ≤ B) (_hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 ∈
          Metric.closedBall 0 R ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R ∧
      ‖(state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).1 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1‖ ≤ rho) :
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
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      K.toReal := by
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
  let bottom := fun second : PhasePoint d =>
    (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  let output (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :=
    definition73SerialOutput (M.atomKind atom) epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : Definition73AllEdgeRealAssociatedVariables d M :=
    presentation.updateAllEdgePhaseTimeState
      (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
      (output time omega v₂, time)
  have first_seed (second : PhasePoint d) :
      (seed second).1 first.1.1 = z₁ := by
    change (definition73BottomSeed (bottom second)).1 first.1.1 = fixed first
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.1 first) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => second))
  have second_seed (second : PhasePoint d) :
      (seed second).1 secondEdge.1.1 = second := by
    change (definition73BottomSeed (bottom second)).1 secondEdge.1.1 = second
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => second))
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 first.1.1 = z₁ := by
    change presentation.updateOutgoingAllEdgePhase _ _ first.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ first.1.1 first.1.2]
    exact first_seed _
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 secondEdge.1.1 =
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have first_top_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 0) =
        (output time omega v₂).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    simp only [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero]
  have second_top_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 1) =
        (output time omega v₂).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    simp only [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one]
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  let h := |epsilon| + rho
  have hh : 0 ≤ h := add_nonneg (abs_nonneg epsilon) hrho
  have outgoing_drift (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d)
      (close : ‖(output time omega v₂).1.1 - (output time omega v₂).2.1‖ ≤ rho) :
      |time| * ‖z₁.2 - v₂‖ ≤ h := by
    cases kind : M.atomKind atom with
    | C =>
      have original_close := close
      simp only [output, kind] at original_close
      exact (AngularPositionPairConstraints.serialOutput_C_angular_position_pair_constraints
        he z₁ time omega v₂ rho).2.2.2.2.2 original_close
    | O =>
      have original_close := close
      simp only [output, kind] at original_close
      exact (AngularPositionPairConstraints.serialOutput_O_angular_position_pair_constraints
        epsilon z₁ time omega v₂ rho).2.2.2 original_close
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ z₁.2 ∈ Metric.closedBall 0 R ∧
        v₂ ∈ Metric.closedBall 0 R ∧ ‖time • (z₁.2 - v₂)‖ ≤ h := by
    have original := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega v₂).1 first.1.1).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega v₂).1 secondEdge.1.1).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).1 -
        ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).1‖ ≤ rho at original
    rw [time_read, first_read, second_read, first_top_read, second_top_read] at original
    refine ⟨original.1, original.2.1, original.2.2.1, ?_⟩
    simpa only [norm_smul, Real.norm_eq_abs] using
      outgoing_drift time omega v₂ original.2.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let sigma := HardSphere.collisionSphereMeasure d Set.univ
  let Afull : ℝ≥0∞ := Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)
  let V : ℝ≥0∞ := C * sigma * volume (Metric.closedBall (0 : Velocity d) R)
  let A : ℝ≥0∞ := C * sigma * Afull
  let region (time : ℝ) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧ ‖time • (z₁.2 - v₂)‖ ≤ h}
  have region_measurable (time : ℝ) : MeasurableSet (region time) := by
    have tube_continuous : Continuous (fun v₂ : Velocity d =>
        ‖time • (z₁.2 - v₂)‖) := by fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le tube_continuous.measurable measurable_const)
  have region_ball (time : ℝ) :
      volume (region time) ≤ volume (Metric.closedBall (0 : Velocity d) R) := by
    apply measure_mono
    intro v₂ member
    simpa only [Metric.mem_closedBall, dist_zero_right] using member.1
  have region_slice (time : ℝ) (away : r ≤ |time|) :
      volume (region time) ≤ Afull * ENNReal.ofReal (h / |time|) := by
    have abspos : 0 < |time| := hr.trans_le away
    have time_ne : time ≠ 0 := abs_pos.mp abspos
    have width_le : h / |time| ≤ 2 := by
      apply (div_le_iff₀ abspos).mpr
      exact hscale.trans (mul_le_mul_of_nonneg_left away (by norm_num))
    have ball_slice :
        volume (region time) ≤ volume (Metric.closedBall (0 : Velocity d) (h / |time|)) := by
      simpa only [region, zero_add] using
        HardSphere.PositionTubeVelocitySlices.volume_full_position_tube_le
          z₁.2 (0 : Velocity d) time R h time_ne
    exact ball_slice.trans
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
  have time_bound : (∫⁻ time in Set.Icc a b, f time) ≤ K :=
    HardSphere.SignedTimeSliceIntegral.lintegral_le_logarithmic_signed_time_slices
      f a b r h hr hrOne hh V A near_bound slice_bound
  let box (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then if v₂ ∈ region time then C else 0 else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time v₂ := by
    by_cases zero : Q (input time omega v₂) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₁, hv₂, tube⟩ := original_support time omega v₂ zero
      have speed₁ : ‖z₁.2‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have speed₂ : ‖v₂‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖z₁.2‖ + ‖v₂‖ := negative_flux_le_speed_sum z₁.2 v₂ omega
          _ ≤ R + R := add_le_add speed₁ speed₂
          _ = 2 * R := (two_mul R).symm
      have member : v₂ ∈ region time := ⟨speed₂, tube⟩
      rw [show box time v₂ = C by simp only [box, ite_eq_left ht, ite_eq_left member]]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (ENNReal.ofReal_le_ofReal (bound (input time omega v₂)))).trans_eq (mul_comm _ _)
  have velocity_integral (time : ℝ) :
      (∫⁻ v₂ : Velocity d, box time v₂ ∂volume) =
        if time ∈ Set.Icc a b then C * volume (region time) else 0 := by
    by_cases ht : time ∈ Set.Icc a b
    · simp only [box, ite_eq_left ht]
      simpa only [Set.indicator_apply] using
        lintegral_indicator_const (μ := (volume : Measure (Velocity d)))
          (region_measurable time) C
    · simp only [box, ite_eq_right ht, lintegral_zero]
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      ∫⁻ time in Set.Icc a b, f time := by
    calc
      _ = ∫⁻ time : ℝ, if time ∈ Set.Icc a b then f time else 0 := by
        simp_rw [velocity_integral]
        apply lintegral_congr
        intro time
        by_cases ht : time ∈ Set.Icc a b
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
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K := by
    rw [lintegral_retainedFixedBottomKernel_normalized_angular hd schedule hpath
      presentations one bottom_shape fixed_shape he fixed hQ.abs.ennreal_ofReal]
    change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)|
      ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ K
    calc
      _ ≤ ∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
        lintegral_mono fun time => lintegral_mono fun omega =>
          lintegral_mono fun v₂ => pointwise time omega v₂
      _ = ∫⁻ time in Set.Icc a b, f time := box_integral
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
      ∂retainedFixedBottomKernel schedule presentations epsilon fixed) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalized_finite.ne factor_nonzero
  have actual_integrable : Integrable Q
      (retainedFixedBottomKernel schedule presentations epsilon fixed) := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using raw_finite
  refine ⟨lower_bound, actual_integrable, ?_⟩
  have signed_le :
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed).toReal := by
    rw [abs_mul, abs_of_pos factor_positive, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal factor_positive.le]
    apply mul_le_mul_of_nonneg_left _ factor_positive.le
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_lintegral_norm
        (μ := retainedFixedBottomKernel schedule presentations epsilon fixed) Q)
  exact signed_le.trans (ENNReal.toReal_mono K_finite lower_bound)

end

end Boltzmann.Molecule.ActualOutgoingPositionPairBound
