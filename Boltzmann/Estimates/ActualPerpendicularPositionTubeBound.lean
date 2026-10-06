module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition92ActualAngularPositionTubeReadbacks
public import Boltzmann.HardSphere.PositionTubeVelocitySlices
public import Boltzmann.HardSphere.SignedTimeSliceIntegral

/-!
# Original C second-top-position tubes on the actual retained source

Locked arXiv:2408.07818v3, original (9.1)/(9.5)
and the position paragraph in Proposition 9.2, complete printed pages 75--78.

The supported position is the literal top slot one of the original C atom.
Its actual angular serial output gives a perpendicular tube with radius
abs epsilon + rho. The external center, signed real time, arbitrary
original fixed tuple, and SAME all-edge/time measurable real Q are kept.

Both incoming speed bounds are used only where Q is nonzero, to bound
the actual flux by 2R. The velocity region depends on the actual collision
normal and stays INSIDE its original sphere integral. No shifted tube
width is used as a collision-flux bound.

The proved perpendicular slice is linearized for width h/abs time <= 2,
derived from h <= 2r and r <= abs time. This requires d>=2 and gives the
literal coefficient (ofReal(2R))*2^(2*d-3). Zero widths, R=0, and d=2
are included without cancellation. Zero and negative times remain in
the signed-time cover; its original interval has no location bound.

The finite normalized lower norm and the strictly positive actual epsilon
factor give genuine unscaled source L1 and the signed K.toReal estimate.
No source identity, L1 assumption, slice-measurability premise, universal
fixed-speed restriction, ambient-AE transfer, or full P9.2 claim is added.
Other slots, the O case, and unrestricted Delta remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPerpendicularPositionTubeBound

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

/-- Literal original C second-top position support gives an explicit
signed-time logarithmic norm bound, actual unscaled source L1, and the
signed bound for the SAME Q at every supplied original fixed tuple. -/
theorem retainedFixedBottom_bound_of_original_perpendicular_position_support
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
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
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho r : ℝ) (center : Position d)
    (_hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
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
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).1 - center‖ ≤ rho) :
    let h := |epsilon| + rho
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
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      K.toReal := by
  have hd : 0 < d := by omega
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
  let bottom := fun second : PhasePoint d =>
    (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : Definition73AllEdgeRealAssociatedVariables d M :=
    presentation.updateAllEdgePhaseTimeState
      (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁,
          (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)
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
  have top_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 1) =
        (definition73SerialOutput .C epsilon
          (time, (z₁,
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one, kind]
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  let h := |epsilon| + rho
  have hh : 0 ≤ h := add_nonneg (abs_nonneg _) hrho
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ z₁.2 ∈ Metric.closedBall 0 R ∧
        v₂ ∈ Metric.closedBall 0 R ∧
        ‖(z₁.1 - center) + time •
          ((z₁.2 - v₂) -
          ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h := by
    have original := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega v₂).1 first.1.1).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega v₂).1 secondEdge.1.1).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).1 - center‖ ≤ rho at original
    rw [time_read, first_read, second_read, top_read] at original
    refine ⟨original.1, original.2.1, original.2.2.1, ?_⟩
    exact (ActualAngularPositionTubeReadbacks.serialOutput_C_angular_external_position_tubes
      he z₁ time omega v₂ center rho).2 original.2.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let sigma := HardSphere.collisionSphereMeasure d Set.univ
  let Aperp : ℝ≥0∞ := ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)
  let V : ℝ≥0∞ := C * sigma * volume (Metric.closedBall (0 : Velocity d) R)
  let A : ℝ≥0∞ := C * sigma * Aperp
  let region (time : ℝ) (omega : HardSphere.CollisionNormal d) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧ ‖(z₁.1 - center) + time •
      ((z₁.2 - v₂) -
          ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖ ≤ h}
  have region_measurable (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      MeasurableSet (region time omega) := by
    have tube_continuous : Continuous (fun v₂ : Velocity d =>
        ‖(z₁.1 - center) + time •
          ((z₁.2 - v₂) -
          ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))‖) := by fun_prop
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
          ENNReal.ofReal (2 * (h / |time|)) ^ (d - 1) :=
        HardSphere.PositionTubeVelocitySlices.volume_perpendicular_position_tube_le
          hd omega z₁.2 (z₁.1 - center) time R h time_ne hR hh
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
  have time_bound : (∫⁻ time in Set.Icc a b, f time) ≤ K :=
    HardSphere.SignedTimeSliceIntegral.lintegral_le_logarithmic_signed_time_slices
      f a b r h hr hrOne hh V A near_bound slice_bound
  let box (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then if v₂ ∈ region time omega then C else 0 else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time omega v₂ := by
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
      have member : v₂ ∈ region time omega := ⟨speed₂, tube⟩
      rw [show box time omega v₂ = C by simp only [box, ite_eq_left ht, ite_eq_left member]]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (ENNReal.ofReal_le_ofReal (bound (input time omega v₂)))).trans_eq (mul_comm _ _)
  have velocity_integral (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, box time omega v₂ ∂volume) =
        if time ∈ Set.Icc a b then C * volume (region time omega) else 0 := by
    by_cases ht : time ∈ Set.Icc a b
    · simp only [box, ite_eq_left ht]
      simpa only [Set.indicator_apply] using
        lintegral_indicator_const (μ := (volume : Measure (Velocity d)))
          (region_measurable time omega) C
    · simp only [box, ite_eq_right ht, lintegral_zero]
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      ∫⁻ time in Set.Icc a b, f time := by
    calc
      _ = ∫⁻ time : ℝ, if time ∈ Set.Icc a b then f time else 0 := by
        simp_rw [velocity_integral]
        apply lintegral_congr
        intro time
        by_cases ht : time ∈ Set.Icc a b
        · simp only [ite_eq_left ht, f]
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
      _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
        lintegral_mono fun time => lintegral_mono fun omega =>
          lintegral_mono fun v₂ => pointwise time omega v₂
      _ = ∫⁻ time in Set.Icc a b, f time := box_integral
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

end Boltzmann.Molecule.ActualPerpendicularPositionTubeBound
