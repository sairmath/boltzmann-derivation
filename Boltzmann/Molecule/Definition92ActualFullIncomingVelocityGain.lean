module

public import Boltzmann.Molecule.Definition92ActualFullFirstPhaseAngularSlice
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Original full-source incoming relative-velocity gain

Locked source: arXiv:2408.07818v3, the original full angular formula
(9.6) and the incoming pair {1,2} in Proposition 9.2(2), printed pages
75--78. The original first incoming position and velocity are integrated
outside the genuine angular source slice. On nonzero values of the SAME
original test, the incoming relative-velocity condition bounds the flux
by delta and confines the second velocity to a ball centered at the first.
Exact Haar translation makes its volume independent of that center.

Original first-position and first-velocity support provide the remaining
two finite volumes. No absolute bound on the second speed is needed.
Both C and O atoms are allowed. No fixed flag is changed, and no source
law, L1 premise, or unrelated ambient-AE support is assumed. The original
normalization leaves exactly one inverse epsilon power. Its positivity
then gives genuine unscaled-source integrability before the signed bound.
This is a finite original-source bound, not a logarithmic coefficient-one
estimate, unrestricted Delta, or complete Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullIncomingVelocityGain

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualFullFirstPhaseAngularSlice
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

private theorem negative_flux_le_relative_speed {d : ℕ}
    (v₁ v₂ : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖v₁ - v₂‖ := by
  have inner_bound : |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ| ≤ ‖v₁ - v₂‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (v₁ - v₂) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)

/-- The incoming pair {1,2} gives a translated-ball gain for the SAME
original full-source test. Original first-phase support is integrated, not
turned into a fixed end. The three conclusions retain the normalized norm
bound, unscaled actual-source L1, and the existing signed functional. -/
theorem fullRegularAssociated_bound_of_original_incoming_velocity_support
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
    (B a b S R delta : ℝ) (x₀ : Position d)
    (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
    (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).1 ∈ Metric.closedBall x₀ S ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).2 ∈ Metric.closedBall 0 R ∧
      ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            1))).2‖ ≤ delta) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) delta) *
      volume (Metric.closedBall x₀ S) *
      volume (Metric.closedBall (0 : Velocity d) R)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ∧
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (epsilon ^ (d - 1))⁻¹ * B * delta *
        (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) delta)).toReal *
        (volume (Metric.closedBall x₀ S)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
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
      (input time omega x₁ v₁ v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d)
      (nonzero : Q (input time omega x₁ v₁ v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ x₁ ∈ Metric.closedBall x₀ S ∧
        v₁ ∈ Metric.closedBall 0 R ∧ ‖v₁ - v₂‖ ≤ delta := by
    have h := support (input time omega x₁ v₁ v₂) nonzero
    change (input time omega x₁ v₁ v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).1 ∈ Metric.closedBall x₀ S ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega x₁ v₁ v₂).1 firstStar).2 -
        ((input time omega x₁ v₁ v₂).1 secondStar).2‖ ≤ delta at h
    simpa only [time_read, first_read, second_read] using h
  have translated_volume (v₁ : Velocity d) : volume (Metric.closedBall v₁ delta) =
      volume (Metric.closedBall (0 : Velocity d) delta) :=
    Measure.addHaar_closedBall_center (volume : Measure (Velocity d)) v₁ delta
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta
  let innerBox (v₁ : Velocity d) (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if v₂ ∈ Metric.closedBall v₁ delta then C else 0
    else 0
  let box (x₁ : Position d) (v₁ : Velocity d) (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if x₁ ∈ Metric.closedBall x₀ S then
      if v₁ ∈ Metric.closedBall 0 R then innerBox v₁ time v₂ else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)| ≤ box x₁ v₁ time v₂ := by
    by_cases nonzero : Q (input time omega x₁ v₁ v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hx, hv₁, close⟩ := original_support time omega x₁ v₁ v₂ nonzero
      have hv₂ : v₂ ∈ Metric.closedBall v₁ delta := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact close
      have flux : -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ delta :=
        (negative_flux_le_relative_speed v₁ v₂ omega).trans close
      rw [show box x₁ v₁ time v₂ = C by
        simp only [box, innerBox, ite_eq_left hx, ite_eq_left hv₁, ite_eq_left ht, ite_eq_left hv₂]]
      calc
        _ ≤ ENNReal.ofReal delta * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega x₁ v₁ v₂)))
        _ = C := mul_comm _ _
  have inner_integral (v₁ : Velocity d) :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        innerBox v₁ time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      C * volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) delta) := by
    simp only [innerBox, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, lintegral_const]
    calc
      _ = (C * volume (Metric.closedBall v₁ delta) *
          HardSphere.collisionSphereMeasure d Set.univ) * volume (Set.Icc a b) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
          measurableSet_Icc (C * volume (Metric.closedBall v₁ delta) *
            HardSphere.collisionSphereMeasure d Set.univ)) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> rfl
      _ = _ := by
        rw [translated_volume]
        ac_rfl
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) delta) *
    volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R)
  have box_integral :
      (∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
        ∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box x₁ v₁ time v₂
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume) = K := by
    simp only [box, lintegral_const_if, inner_integral,
      lintegral_if_mem_const _ _ measurableSet_closedBall]
    dsimp only [K]
    ac_rfl
  have lower_bound :
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K := by
    rw [fullRegularAssociatedLIntegral_eq_firstPhase_angular
      hd schedule hpath hfull presentations one bottom_shape he hQ.abs.ennreal_ofReal]
    apply mul_le_mul_right
    change (∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)|
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume) ≤ K
    rw [← box_integral]
    exact lintegral_mono fun x₁ => lintegral_mono fun v₁ =>
      lintegral_mono fun time => lintegral_mono fun omega =>
        lintegral_mono fun v₂ => pointwise time omega x₁ v₁ v₂
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have relative_finite : volume (Metric.closedBall (0 : Velocity d) delta) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have position_finite : volume (Metric.closedBall x₀ S) ≠ ∞ := measure_closedBall_lt_top.ne
  have velocity_finite : volume (Metric.closedBall (0 : Velocity d) R) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ := by
    dsimp only [K, C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top) interval_finite)
            (measure_ne_top _ _)) relative_finite) position_finite) velocity_finite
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
        ENNReal.toReal_ofReal hdelta,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg he.le _))]
      ring

end

end Boltzmann.Molecule.ActualFullIncomingVelocityGain
