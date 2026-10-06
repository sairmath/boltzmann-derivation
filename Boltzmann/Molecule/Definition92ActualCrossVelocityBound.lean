module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.HardSphere.PerpendicularVelocityVolume

/-!
# Actual C cross-pair velocity proximity and its perpendicular volume bound

Locked arXiv:2408.07818v3, Proposition 9.2(1),
the literal C pair {1,4} in (9.14) and perpendicular case of (9.21),
using the original one-fixed-bottom formula (9.5), printed pages 75--78.

The original bottom-slot-zero/top-slot-one velocity gap is read back
pointwise on the actual angular source as the perpendicular relative
velocity. The original nonzero test support bounds BOTH incoming speeds;
only there the negative collision flux is at most 2R. The actual
perpendicular velocity set uses the generic uniform ordinary-volume
bound for every original fixed velocity and every normal.

The SAME original all-edge/time Q, every original fixed tuple, literal
clock interval, and unnormalized sphere measure are retained. No source
identity, volume bound, integrability or disintegration premise is added.
Finiteness of the normalized norm integral and positivity of the original
factor yield genuine UNSCALED source L1 and then the signed bound.

The exact cylinder bound is valid for positive dimension, including its
zero-radius cases. A small epsilon gain requires dimension at least two
and is separate. This is not the position/tube cases, other fixed
orientations, ambient-AE transport, unrestricted Delta or complete P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossVelocityBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration ActualOneFixedBottomAngular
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

private theorem cross_velocity_gap
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    ‖z₁.2 - (definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).2.2‖ =
      ‖(z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ := by
  have displacement : z₁.1 -
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d)) +
      time • (z₁.2 - v₂) = epsilon • (omega : Velocity d) := by module
  have normal : definition73ContactNormal epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))) =
      (omega : Velocity d) := by
    change epsilon⁻¹ • (z₁.1 -
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d)) +
      time • (z₁.2 - v₂)) = (omega : Velocity d)
    rw [displacement, ← mul_smul, inv_mul_cancel₀ he.ne', one_smul]
  change ‖z₁.2 - HardSphere.postPartnerVelocity z₁.2 v₂
    (definition73ContactNormal epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))))‖ = _
  rw [normal, HardSphere.postPartnerVelocity, HardSphere.collisionCoefficient]
  congr 1
  abel

/-- Literal original C cross-pair proximity gives the perpendicular-cylinder
norm majorant, genuine unscaled source L1 and the signed normalized bound.
Both incoming speed bounds are derived only on original nonzero-Q support. -/
theorem retainedFixedBottom_bound_of_original_cross_velocity_support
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R delta : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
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
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R) *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      (ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * (2 * R) * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (2 * R) * (2 * delta) ^ (d - 1) := by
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
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ z₁.2 ∈ Metric.closedBall 0 R ∧
        v₂ ∈ Metric.closedBall 0 R ∧
        ‖(z₁.2 - v₂) -
          ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta := by
    have h := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega v₂).1 first.1.1).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega v₂).1 secondEdge.1.1).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega v₂).1 first.1.1).2 -
        ((input time omega v₂).1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta at h
    simpa only [time_read, second_read, first_read, top_read,
      cross_velocity_gap he] using h
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let V : ℝ≥0∞ := ENNReal.ofReal (2 * R) *
    ENNReal.ofReal (2 * delta) ^ (d - 1)
  let region (omega : HardSphere.CollisionNormal d) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧
      ‖(z₁.2 - v₂) -
        ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta}
  have region_measurable (omega : HardSphere.CollisionNormal d) :
      MeasurableSet (region omega) := by
    have perpendicular_continuous : Continuous (fun v₂ : Velocity d =>
        ‖(z₁.2 - v₂) -
          ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖) := by
      fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le perpendicular_continuous.measurable measurable_const)
  have region_volume (omega : HardSphere.CollisionNormal d) :
      volume (region omega) ≤ V :=
    HardSphere.PerpendicularVelocityVolume.volume_perpendicular_velocity_le
      hd omega z₁.2 R delta hR hdelta
  let box (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if v₂ ∈ region omega then C else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time omega v₂ := by
    by_cases nonzero : Q (input time omega v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₁, hv₂, close⟩ := original_support time omega v₂ nonzero
      have speed₁ : ‖z₁.2‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have speed₂ : ‖v₂‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖z₁.2‖ + ‖v₂‖ := negative_flux_le_speed_sum z₁.2 v₂ omega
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
        if time ∈ Set.Icc a b then C * V else 0 := by
    by_cases ht : time ∈ Set.Icc a b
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
        if time ∈ Set.Icc a b then C * V else 0
        ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [lintegral_const]
    calc
      _ = (C * V * HardSphere.collisionSphereMeasure d Set.univ) *
          volume (Set.Icc a b) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
          measurableSet_Icc (C * V * HardSphere.collisionSphereMeasure d Set.univ)) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> simp
      _ = K := by dsimp only [K]; ac_rfl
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
  calc
    _ ≤ (ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        ∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed).toReal := signed_le
    _ ≤ K.toReal := ENNReal.toReal_mono K_finite lower_bound
    _ = _ := by
      simp only [K, C, V, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR),
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdelta)]
      ring

end

end Boltzmann.Molecule.ActualCrossVelocityBound
