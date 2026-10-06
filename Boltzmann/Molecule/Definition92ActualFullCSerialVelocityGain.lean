module

public import Boltzmann.Molecule.Definition92ActualFullFirstPhaseAngularSlice
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Original full-source C serial velocity gain

Locked source: arXiv:2408.07818v3, equations
(9.1), (9.6), and the normal-component case of (9.21), Proposition 9.2(2),
printed pages 75--78. The actual full-source five-variable angular formula
retains the original molecule, all-edge chart, bottom-pair seed, signed time,
and joint test. The C pairs {1,3} and {2,4} both have gap equal to the
absolute normal component. Their disjunction therefore bounds the original
flux by delta with no factor two.

The first position and both incoming velocities retain their literal box
supports and volumes. No first phase is retagged as fixed, and no source,
slice-integrability, or ambient-AE premise is assumed. Exactly one inverse
epsilon power remains in the normalized bound. Positivity of the original
normalization then yields genuine unscaled-source L1 before the signed
bound. This is not an incoming delta^d volume gain, a logarithmic consumer,
an O-serial assertion, or complete Proposition 9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullCSerialVelocityGain

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualFullFirstPhaseAngularSlice ActualVelocityPairReadbacks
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

/-- Either literal C serial pair gives the same delta flux gain for the
SAME original full-source test. The three conclusions are the normalized
norm bound, actual unscaled-source L1, and the existing signed functional.
The original first-position and two incoming-velocity volumes remain. -/
theorem fullRegularAssociated_bound_of_original_C_serial_velocity_support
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b S R₁ R₂ delta : ℝ) (x₀ : Position d)
    (hB : 0 ≤ B) (hdelta : 0 ≤ delta)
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
          1))).2 ∈ Metric.closedBall 0 R₂ ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            0))).2‖ ≤ delta ∨
       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            1))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            1))).2‖ ≤ delta)) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R₂) *
      volume (Metric.closedBall x₀ S) *
      volume (Metric.closedBall (0 : Velocity d) R₁)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ∧
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (epsilon ^ (d - 1))⁻¹ * B * delta *
        (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R₂)).toReal *
        (volume (Metric.closedBall x₀ S)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R₁)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have kind : M.atomKind atom = .C := hC
  let chart := bottomPairChart d hpath presentation bottom_shape
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let first : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩
  let second : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 1, (bottom_shape _).mpr (Or.inr rfl)⟩
  let firstStar := (definition73FullStarEdgeEquiv hfull).symm first.1
  let secondStar := (definition73FullStarEdgeEquiv hfull).symm second.1
  let topFirstStar :=
    (definition73FullStarEdgeEquiv hfull).symm (presentation.topEdgeAtSlot 0)
  let topSecondStar :=
    (definition73FullStarEdgeEquiv hfull).symm (presentation.topEdgeAtSlot 1)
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
  have top_first_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 topFirstStar =
        (definition73SerialOutput .C epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero, kind]
  have top_second_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 topSecondStar =
        (definition73SerialOutput .C epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one, kind]
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d)
      (nonzero : Q (input time omega x₁ v₁ v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ x₁ ∈ Metric.closedBall x₀ S ∧
        v₁ ∈ Metric.closedBall 0 R₁ ∧ v₂ ∈ Metric.closedBall 0 R₂ ∧
        |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ| ≤ delta := by
    have h := support (input time omega x₁ v₁ v₂) nonzero
    change (input time omega x₁ v₁ v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).1 ∈ Metric.closedBall x₀ S ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).2 ∈ Metric.closedBall 0 R₁ ∧
      ((input time omega x₁ v₁ v₂).1 secondStar).2 ∈ Metric.closedBall 0 R₂ ∧
      (‖((input time omega x₁ v₁ v₂).1 firstStar).2 -
          ((input time omega x₁ v₁ v₂).1 topFirstStar).2‖ ≤ delta ∨
       ‖((input time omega x₁ v₁ v₂).1 secondStar).2 -
          ((input time omega x₁ v₁ v₂).1 topSecondStar).2‖ ≤ delta) at h
    rw [time_read, first_read, second_read, top_first_read, top_second_read] at h
    obtain ⟨ht, hx, hv₁, hv₂, close⟩ := h
    refine ⟨ht, hx, hv₁, hv₂, ?_⟩
    have identities := serialOutput_C_angular_remaining_velocity_pairs
      he (x₁, v₁) time omega v₂
    rcases close with first_close | second_close
    · exact (identities.2.2.1.symm.trans identities.2.2.2.1).symm.trans_le first_close
    · exact identities.2.2.2.1.symm.trans_le second_close
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal delta
  let innerBox (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if v₂ ∈ Metric.closedBall 0 R₂ then C else 0
    else 0
  let box (x₁ : Position d) (v₁ : Velocity d) (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    if x₁ ∈ Metric.closedBall x₀ S then
      if v₁ ∈ Metric.closedBall 0 R₁ then innerBox time v₂ else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)| ≤ box x₁ v₁ time v₂ := by
    by_cases nonzero : Q (input time omega x₁ v₁ v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hx, hv₁, hv₂, close⟩ := original_support time omega x₁ v₁ v₂ nonzero
      have flux : -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ delta := by
        rw [← max_neg_neg, neg_zero]
        exact (max_le (neg_le_abs _) (abs_nonneg _)).trans close
      rw [show box x₁ v₁ time v₂ = C by
        simp only [box, innerBox, ite_eq_left hx, ite_eq_left hv₁, ite_eq_left ht, ite_eq_left hv₂]]
      calc
        _ ≤ ENNReal.ofReal delta * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega x₁ v₁ v₂)))
        _ = C := mul_comm _ _
  have inner_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        innerBox time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      C * volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) R₂) := by
    simp only [innerBox, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, lintegral_const]
    calc
      _ = (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
          HardSphere.collisionSphereMeasure d Set.univ) * volume (Set.Icc a b) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
          measurableSet_Icc (C * volume (Metric.closedBall (0 : Velocity d) R₂) *
            HardSphere.collisionSphereMeasure d Set.univ)) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> rfl
      _ = _ := by ac_rfl
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R₂) *
    volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R₁)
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
  have second_velocity_finite : volume (Metric.closedBall (0 : Velocity d) R₂) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have position_finite : volume (Metric.closedBall x₀ S) ≠ ∞ := measure_closedBall_lt_top.ne
  have first_velocity_finite : volume (Metric.closedBall (0 : Velocity d) R₁) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ := by
    dsimp only [K, C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top) interval_finite)
            (measure_ne_top _ _)) second_velocity_finite) position_finite) first_velocity_finite
  have upper_finite : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top K_finite
  have normalized_finite := lt_of_le_of_lt lower_bound (lt_top_iff_ne_top.mpr upper_finite)
  have factor_positive : 0 < definition73AssociatedEpsilonFactor d M epsilon := zpow_pos he _
  have factor_nonzero : ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr factor_positive
  have raw_finite : (∫⁻ state, ENNReal.ofReal |Q state|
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
        (fun state => ENNReal.ofReal |Q state|)).toReal := by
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
        (fun state => ENNReal.ofReal |Q state|)).toReal := signed_le
    _ ≤ (ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K).toReal :=
      ENNReal.toReal_mono upper_finite lower_bound
    _ = _ := by
      simp only [K, C, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal hdelta,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg he.le _))]
      ring

end

end Boltzmann.Molecule.ActualFullCSerialVelocityGain
