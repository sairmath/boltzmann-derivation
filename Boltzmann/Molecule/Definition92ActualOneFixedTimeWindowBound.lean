module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# A time-window bound for the actual original one-fixed-bottom source

Locked source: arXiv:2408.07818v3, Proposition 9.2(1), the first case of
(9.14), using the proved original-source formula (9.5), printed pages 75--78.

The SAME original all-edge/time real test is bounded pointwise and supported
in a closed time window and the two literal incoming velocity balls. The
original fixed tuple is arbitrary and remains in every source and seed.
Its velocity bound is derived only when that test is nonzero; no separate
bound on the supplied fixed tuple is assumed. Pointwise original bottom
and clock readbacks justify every use of the support hypothesis.

The exact majorant has window width twice its radius, one incoming speed
sum, the unnormalized sphere mass and one remaining velocity-ball volume.
It proves both a normalized norm bound and genuine UNSCALED source L1,
using positivity of the actual original epsilon factor. There is no L1,
source identity, support-volume or conditional disintegration premise.
No logarithmic corollary, ambient essential-supremum transfer, unrestricted
Delta, other case of (9.14), or complete Proposition 9.2 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTimeWindowBound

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

/-- Original pointwise time/velocity support gives the exact time-window
majorant, unscaled retained-source integrability, and a signed normalized
bound for EVERY original fixed tuple, without a fixed-speed hypothesis. -/
theorem retainedFixedBottom_bound_of_original_time_support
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
    (B tstar delta R₁ R₂ : ℝ)
    (hB : 0 ≤ B) (hdelta : 0 ≤ delta) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈
        Set.Icc (tstar - delta) (tstar + delta) ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 ∈
          Metric.closedBall 0 R₁ ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R₂) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂) *
      volume (Set.Icc (tstar - delta) (tstar + delta)) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R₂)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * (R₁ + R₂) * (2 * delta) *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R₂)).toReal := by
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
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc (tstar - delta) (tstar + delta) ∧
        z₁.2 ∈ Metric.closedBall 0 R₁ ∧ v₂ ∈ Metric.closedBall 0 R₂ := by
    have h := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc (tstar - delta) (tstar + delta) ∧
      ((input time omega v₂).1 first.1.1).2 ∈ Metric.closedBall 0 R₁ ∧
      ((input time omega v₂).1 secondEdge.1.1).2 ∈ Metric.closedBall 0 R₂ at h
    simpa only [time_read, first_read, second_read] using h
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂)
  let box (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc (tstar - delta) (tstar + delta) then
      if v₂ ∈ Metric.closedBall 0 R₂ then C else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time v₂ := by
    by_cases nonzero : Q (input time omega v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₁, hv₂⟩ := original_support time omega v₂ nonzero
      have norm₁ : ‖z₁.2‖ ≤ R₁ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have norm₂ : ‖v₂‖ ≤ R₂ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ R₁ + R₂ :=
        (negative_flux_le_speed_sum z₁.2 v₂ omega).trans (add_le_add norm₁ norm₂)
      rw [show box time v₂ = C by simp only [box, ite_eq_left ht, ite_eq_left hv₂]]
      calc
        _ ≤ ENNReal.ofReal (R₁ + R₂) * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega v₂)))
        _ = C := mul_comm _ _
  let K : ℝ≥0∞ := C * volume (Set.Icc (tstar - delta) (tstar + delta)) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R₂)
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [box, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, lintegral_const]
    calc
      _ = (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
          HardSphere.collisionSphereMeasure d Set.univ) *
          volume (Set.Icc (tstar - delta) (tstar + delta)) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ)
          (Set.Icc (tstar - delta) (tstar + delta)) measurableSet_Icc
          (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
            HardSphere.collisionSphereMeasure d Set.univ)) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> rfl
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
    rw [← box_integral]
    exact lintegral_mono fun time => lintegral_mono fun omega =>
      lintegral_mono fun v₂ => pointwise time omega v₂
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
      ∂retainedFixedBottomKernel schedule presentations epsilon fixed) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalized_finite.ne factor_nonzero
  have actual_integrable : Integrable Q
      (retainedFixedBottomKernel schedule presentations epsilon fixed) := by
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
      simp only [K, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal (add_nonneg hR₁ hR₂), interval_real]

end

end Boltzmann.Molecule.ActualOneFixedTimeWindowBound
