module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Actual first-serial velocity proximity controls the incoming flux

Locked source: arXiv:2408.07818v3,
Proposition 9.2(1), the C-atom pair {1,3} in (9.14), using (9.1), (9.5)
and the normal-component case of (9.21), printed pages 75--78.

The SAME original all-edge/time real test is supported where the literal
bottom-slot-zero and its serial top-slot-zero velocities differ by at most
delta. On the actual angular input, the contact normal is exactly omega
and the C serial rule makes that velocity difference have norm equal to
the absolute normal relative velocity. Thus the incoming negative-part
flux is at most delta, without an additional incoming-sign hypothesis.

The original fixed-bottom tuple is arbitrary and retained in the actual
kernel and every seed. No fixed-speed, integrability, source identity,
support-volume or conditional-disintegration premise is assumed. The
finite time/velocity box gives the normalized norm bound and genuine
UNSCALED source L1, using positivity of the original epsilon factor.
The sphere is unnormalized, the time interval is literal, and there is
no surviving inverse epsilon factor in the signed bound.

This is the regular-source C-only {1,3} branch, not its invalid O-atom
analogue, all velocity pairs, perpendicular/tube geometry, ambient-AE
transport, unrestricted Delta or complete Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFirstSerialVelocityBound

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

private theorem first_serial_velocity_gap
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
    (v₂ : Velocity d) :
    ‖z₁.2 - (definition73SerialOutput .C epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).1.2‖ =
      |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| := by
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
  change ‖z₁.2 - HardSphere.postVelocity z₁.2 v₂
    (definition73ContactNormal epsilon
      (time, (z₁,
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))))‖ = _
  rw [normal, HardSphere.postVelocity]
  have difference : z₁.2 - (z₁.2 -
      HardSphere.collisionCoefficient z₁.2 v₂ (omega : Velocity d) • (omega : Velocity d)) =
      HardSphere.collisionCoefficient z₁.2 v₂ (omega : Velocity d) •
        (omega : Velocity d) := by abel
  rw [difference]
  simp only [norm_smul, Real.norm_eq_abs,
    HardSphere.CollisionNormal.norm_coe, mul_one, HardSphere.collisionCoefficient]

/-- Literal original C first-serial velocity proximity gives the exact
finite-box norm majorant, unscaled actual-source L1 and a signed normalized
bound for EVERY original fixed tuple. No separate fixed-speed bound occurs. -/
theorem retainedFixedBottom_bound_of_original_first_serial_velocity_support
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
    (B a b delta R : ℝ) (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (state.1 ((presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2 ∈
          Metric.closedBall 0 R ∧
      ‖(state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 -
        (state.1 ((presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state|
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      B * delta * (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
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
      (input time omega v₂).1 (presentation.topEdgeAtSlot 0) =
        (definition73SerialOutput .C epsilon
          (time, (z₁,
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero, kind]
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) (nonzero : Q (input time omega v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ v₂ ∈ Metric.closedBall 0 R ∧
        |⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ| ≤ delta := by
    have h := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega v₂).1 secondEdge.1.1).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega v₂).1 first.1.1).2 -
        ((input time omega v₂).1 (presentation.topEdgeAtSlot 0)).2‖ ≤ delta at h
    simpa only [time_read, second_read, first_read, top_read,
      first_serial_velocity_gap he] using h
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta
  let box (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if v₂ ∈ Metric.closedBall 0 R then C else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time v₂ := by
    by_cases nonzero : Q (input time omega v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₂, close⟩ := original_support time omega v₂ nonzero
      have flux : -min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ delta := by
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
          HardSphere.collisionSphereMeasure d Set.univ) * volume (Set.Icc a b) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
          measurableSet_Icc (C * volume (Metric.closedBall (0 : Velocity d) R) *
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
      simp only [K, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal hdelta]

end

end Boltzmann.Molecule.ActualFirstSerialVelocityBound
