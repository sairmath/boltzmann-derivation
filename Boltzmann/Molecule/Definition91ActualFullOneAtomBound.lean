module

public import Boltzmann.Molecule.Definition91ActualFullOneAtomAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# An actual-source compact-support bound for one full atom

Locked source: arXiv:2408.07818v3,
Proposition 9.1(3), equations (9.6)--(9.7), printed pages 75--77.

The measurable real test is the SAME original star/time test. Its bound
and support are pointwise on that original carrier; the support reads the
two literal original bottom slots and the actual original atom clock.
The actual source formula supplies the angular variables, and pointwise
bottom-update invariance reads the original support back at every angular
parameter, not merely almost everywhere for an unrelated ambient volume.

The majorant retains the exact closed-ball and interval volumes, the
unnormalized sphere mass, one speed sum, and one remaining inverse radius
power. Finiteness of the normalized norm integral implies integrability
for the UNSCALED actual source only after proving its original scalar is
strictly positive. No L1 input, source identity premise, fixed retagging,
implicit probability normalization, coefficient-one logarithmic estimate,
ambient essential-supremum transfer, or unrestricted Delta is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOneAtomBound

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualFullOneAtomAngular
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

/-- The exact compact-support majorant for the original full one-atom
regular source. The conjunction records the normalized lower-norm bound,
genuine unscaled-source integrability, and the signed existing associated
functional bound. All support hypotheses are on original literal readers. -/
theorem fullRegularAssociated_bound_of_original_support
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b S R₁ R₂ : ℝ) (x₀ : Position d)
    (hB : 0 ≤ B) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).1 ∈ Metric.closedBall x₀ S ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).2 ∈ Metric.closedBall 0 R₁ ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          1))).2 ∈ Metric.closedBall 0 R₂) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂) *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall x₀ S) *
      volume (Metric.closedBall (0 : Velocity d) R₁) *
      volume (Metric.closedBall (0 : Velocity d) R₂)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ∧
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (epsilon ^ (d - 1))⁻¹ * B * (R₁ + R₂) *
        (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall x₀ S)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R₁)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R₂)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let chart := bottomPairChart d hpath presentation bottom_shape
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let first : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩
  let second : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 1, (bottom_shape _).mpr (Or.inr rfl)⟩
  let firstStar := (definition73FullStarEdgeEquiv hfull).symm first.1
  let secondStar := (definition73FullStarEdgeEquiv hfull).symm second.1
  let seed : PhasePoint d × PhasePoint d → Definition73AllEdgeRealAssociatedVariables d M :=
    fun phases => definition73BottomSeed (chart.symm phases)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) : Definition73RealAssociatedVariables d M :=
    E.symm (presentation.updateAllEdgePhaseTimeState
      (seed ((x₁, v₁),
        (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, ((x₁, v₁),
          (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂))), time))
  have first_seed (phases : PhasePoint d × PhasePoint d) :
      (seed phases).1 first.1 = phases.1 := by
    change (definition73BottomSeed (chart.symm phases)).1 first.1 = _
    rw [definition73BottomSeed_bottom]
    have readers := chart.apply_symm_apply phases
    rw [bottomPairChart_apply] at readers
    exact congrArg Prod.fst readers
  have second_seed (phases : PhasePoint d × PhasePoint d) :
      (seed phases).1 second.1 = phases.2 := by
    change (definition73BottomSeed (chart.symm phases)).1 second.1 = _
    rw [definition73BottomSeed_bottom]
    have readers := chart.apply_symm_apply phases
    rw [bottomPairChart_apply] at readers
    exact congrArg Prod.snd readers
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 firstStar = (x₁, v₁) := by
    change presentation.updateOutgoingAllEdgePhase _ _ first.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ first.1 first.2]
    exact first_seed _
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 secondStar =
        (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ second.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ second.1 second.2]
    exact second_seed _
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).2 atom = time := by
    exact presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d)
      (nonzero : Q (input time omega x₁ v₁ v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ x₁ ∈ Metric.closedBall x₀ S ∧
        v₁ ∈ Metric.closedBall 0 R₁ ∧ v₂ ∈ Metric.closedBall 0 R₂ := by
    have h := support (input time omega x₁ v₁ v₂) nonzero
    change (input time omega x₁ v₁ v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).1 ∈ Metric.closedBall x₀ S ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).2 ∈ Metric.closedBall 0 R₁ ∧
      ((input time omega x₁ v₁ v₂).1 secondStar).2 ∈ Metric.closedBall 0 R₂ at h
    simpa only [time_read, first_read, second_read] using h
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (R₁ + R₂)
  let box (time : ℝ) (x₁ : Position d) (v₁ v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if x₁ ∈ Metric.closedBall x₀ S then
        if v₁ ∈ Metric.closedBall 0 R₁ then
          if v₂ ∈ Metric.closedBall 0 R₂ then C else 0
        else 0
      else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)| ≤ box time x₁ v₁ v₂ := by
    by_cases nonzero : Q (input time omega x₁ v₁ v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hx, hv₁, hv₂⟩ := original_support time omega x₁ v₁ v₂ nonzero
      have norm₁ : ‖v₁‖ ≤ R₁ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have norm₂ : ‖v₂‖ ≤ R₂ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ R₁ + R₂ :=
        (negative_flux_le_speed_sum v₁ v₂ omega).trans (add_le_add norm₁ norm₂)
      simpa only [box, ite_eq_left ht, ite_eq_left hx, ite_eq_left hv₁, ite_eq_left hv₂, C, mul_comm] using
        mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
          (ENNReal.ofReal_le_ofReal (bound (input time omega x₁ v₁ v₂)))
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ * volume (Metric.closedBall x₀ S) *
    volume (Metric.closedBall (0 : Velocity d) R₁) *
    volume (Metric.closedBall (0 : Velocity d) R₂)
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d,
        ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d,
          box time x₁ v₁ v₂ ∂volume ∂volume ∂volume
          ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [box, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, lintegral_const]
    calc
      _ = (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
          volume (Metric.closedBall (0 : Velocity d) R₁) *
          volume (Metric.closedBall x₀ S) * HardSphere.collisionSphereMeasure d Set.univ) *
          volume (Set.Icc a b) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
          measurableSet_Icc (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
            volume (Metric.closedBall (0 : Velocity d) R₁) *
            volume (Metric.closedBall x₀ S) * HardSphere.collisionSphereMeasure d Set.univ)) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> rfl
      _ = K := by dsimp only [K]; ac_rfl
  have lower_bound :
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K := by
    rw [fullRegularAssociatedLIntegral_eq_angular hd schedule hpath hfull presentations
      one bottom_shape he hQ.abs.ennreal_ofReal]
    apply mul_le_mul_right
    change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)|
        ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ K
    rw [← box_integral]
    exact lintegral_mono fun time => lintegral_mono fun omega =>
      lintegral_mono fun x₁ => lintegral_mono fun v₁ =>
        lintegral_mono fun v₂ => pointwise time omega x₁ v₁ v₂
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have position_finite : volume (Metric.closedBall x₀ S) ≠ ∞ := measure_closedBall_lt_top.ne
  have velocity₁_finite : volume (Metric.closedBall (0 : Velocity d) R₁) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have velocity₂_finite : volume (Metric.closedBall (0 : Velocity d) R₂) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ := by
    dsimp only [K, C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top) interval_finite)
            (measure_ne_top _ _)) position_finite) velocity₁_finite) velocity₂_finite
  have upper_finite : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top K_finite
  have normalized_finite := lt_of_le_of_lt lower_bound (lt_top_iff_ne_top.mpr upper_finite)
  have factor_positive : 0 < definition73AssociatedEpsilonFactor d M epsilon := zpow_pos he _
  have factor_nonzero : ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr factor_positive
  have raw_finite : (∫⁻ input, ENNReal.ofReal |Q input|
      ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalized_finite.ne factor_nonzero
  have actual_integrable : Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using raw_finite
  refine ⟨lower_bound, actual_integrable, ?_⟩
  have signed_le :
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|)).toReal := by
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
      RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [abs_mul, abs_of_pos factor_positive, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal factor_positive.le]
    apply mul_le_mul_of_nonneg_left _ factor_positive.le
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_lintegral_norm (μ := schedule.definition73FullRegularAssociatedMeasure
        hfull hpath presentations epsilon) Q)
  calc
    _ ≤ (schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|)).toReal := signed_le
    _ ≤ (ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K).toReal :=
      ENNReal.toReal_mono upper_finite lower_bound
    _ = _ := by
      simp only [K, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal (add_nonneg hR₁ hR₂),
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg he.le _))]
      ring

end

end Boltzmann.Molecule.ActualFullOneAtomBound
