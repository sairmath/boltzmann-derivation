module

public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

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

namespace Boltzmann.Molecule.Section14ThreeBottomAngularNormal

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

private theorem flux_le_weight {d : ℕ}
    (first second : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪first - second, (omega : Velocity d)⟫_ℝ) 0 ≤ 1 + ‖first - second‖ := by
  have inner : |⟪first - second, (omega : Velocity d)⟫_ℝ| ≤ ‖first - second‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (first - second) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact (max_le ((neg_le_abs _).trans inner) (norm_nonneg _)).trans (by linarith)

theorem retainedFixedBottom_angular_gaussian_normal_bound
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
    (B tstar delta gamma : ℝ) (BNonnegative : 0 ≤ B) (gammaPositive : 0 < gamma)
    (bound : ∀ state, |Q state| *
      (1 + ‖(state.1 ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 - (state.1 ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖) ≤
        B * Real.exp (-gamma * ‖(state.1 ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ^ 2))
    (support : ∀ state, Q state ≠ 0 →
      state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc (tstar - delta) (tstar + delta)) :
    let K : ℝ≥0∞ := ENNReal.ofReal B *
      volume (Set.Icc (tstar - delta) (tstar + delta)) *
      Estimates.collisionLocalizationMass gamma d
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, ENNReal.ofReal |Q state| ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤ K ∧
      Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤ K.toReal := by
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
      time ∈ Set.Icc (tstar - delta) (tstar + delta) := by
    have supported := support (input time omega v₂) nonzero
    change (input time omega v₂).2 atom ∈ _ at supported
    rwa [time_read] at supported
  have original_bound (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      |Q (input time omega v₂)| * (1 + ‖z₁.2 - v₂‖) ≤
        B * Real.exp (-gamma * ‖v₂‖ ^ 2) := by
    have weighted := bound (input time omega v₂)
    change |Q (input time omega v₂)| *
      (1 + ‖((input time omega v₂).1 first.1.1).2 -
        ((input time omega v₂).1 secondEdge.1.1).2‖) ≤
      B * Real.exp (-gamma * ‖((input time omega v₂).1 secondEdge.1.1).2‖ ^ 2) at weighted
    simpa only [first_read, second_read] using weighted
  let box (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc (tstar - delta) (tstar + delta) then ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * ‖v₂‖ ^ 2)) else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time v₂ := by
    by_cases zero : Q (input time omega v₂) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · have ht := original_support time omega v₂ zero
      simp only [box, ite_eq_left ht]
      have weighted := original_bound time omega v₂
      have realBound : (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          |Q (input time omega v₂)| ≤ B * Real.exp (-gamma * ‖v₂‖ ^ 2) := by
        calc
          _ ≤ (1 + ‖z₁.2 - v₂‖) * |Q (input time omega v₂)| :=
            mul_le_mul_of_nonneg_right (flux_le_weight _ _ _) (abs_nonneg _)
          _ = |Q (input time omega v₂)| * (1 + ‖z₁.2 - v₂‖) := mul_comm _ _
          _ ≤ _ := weighted
      rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (min_le_right _ _)), ← ENNReal.ofReal_mul BNonnegative]
      exact ENNReal.ofReal_le_ofReal realBound
  let K : ℝ≥0∞ := ENNReal.ofReal B *
    volume (Set.Icc (tstar - delta) (tstar + delta)) *
    Estimates.collisionLocalizationMass gamma d
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [box, lintegral_const_if, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
    change (∫⁻ time : ℝ, if time ∈ Set.Icc (tstar - delta) (tstar + delta) then
      ENNReal.ofReal B * (Estimates.gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ) else 0) = K
    calc
      _ = (ENNReal.ofReal B * (Estimates.gaussianMass gamma d *
          HardSphere.collisionSphereMeasure d Set.univ)) * volume (Set.Icc (tstar - delta) (tstar + delta)) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc (tstar - delta) (tstar + delta)) measurableSet_Icc
          (ENNReal.ofReal B * (Estimates.gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ))) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> rfl
      _ = K := by
        dsimp only [K, Estimates.collisionLocalizationMass]
        ac_rfl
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

end

end Boltzmann.Molecule.Section14ThreeBottomAngularNormal
