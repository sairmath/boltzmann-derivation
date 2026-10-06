module

public import Boltzmann.Molecule.Definition92ActualFullPositionInnerAngular
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition92ActualAngularPositionTubeReadbacks
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Original full-source external-position gain at any canonical slot

Locked arXiv:2408.07818v3, original (9.1)/(9.6)
and the external-position alternative of Proposition 9.2(2), (9.16),
complete printed pages 75--78. Each literal original position is x1 plus
a shift depending only on time, normal and the two incoming velocities.
The original full angular formula puts x1 innermost. Proximity to a fixed
external center then restricts x1 to one translated ball of radius rho.
Its ordinary Haar volume is independent of the shift and the center.

Both C and O atoms and all four supplied canonical slots are retained.
The proof uses the SAME original star/time Q, original full flags and
source chart. Both incoming speed bounds are used only on nonzero Q,
where the negative collision flux is at most 2R. There is no first-position
box, fixed-end retagging, source-law or L1 premise, and no factor four.
Exactly one inverse epsilon power remains. Finiteness gives actual raw
source L1 before the signed estimate. This is a finite original-source
bound, not a logarithmic consumer, weighted or essential-supremum result,
unrestricted Delta, or complete Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullExternalPositionGain

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualFullPositionInnerAngular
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

/-- Proximity of any supplied original four-slot position to the external
center gives one translated-position-ball factor on the actual full
source, together with unscaled source L1 and the signed normalized bound. -/
theorem fullRegularAssociated_bound_of_original_external_position_support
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
    (i : Fin 4) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b R rho : ℝ) (xstar : Position d)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (_hrho : 0 ≤ rho)
    (bound : ∀ input, |Q input| ≤ B)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ input, Q input ≠ 0 →
        input.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          (presentation.bottomEdgeAtSlot 0))).2 ∈ Metric.closedBall 0 R ∧
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          (presentation.bottomEdgeAtSlot 1))).2 ∈ Metric.closedBall 0 R ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xstar‖ ≤ rho) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R) *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Position d) rho) *
      volume (Metric.closedBall (0 : Velocity d) R) *
      volume (Metric.closedBall (0 : Velocity d) R)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K ∧
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (epsilon ^ (d - 1))⁻¹ * B * (2 * R) *
        (volume (Set.Icc a b)).toReal *
        (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Position d) rho)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let chart := bottomPairChart d hpath presentation bottom_shape
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
  let first : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩
  let second : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 1, (bottom_shape _).mpr (Or.inr rfl)⟩
  let firstStar := (definition73FullStarEdgeEquiv hfull).symm first.1
  let secondStar := (definition73FullStarEdgeEquiv hfull).symm second.1
  let topZeroStar := (definition73FullStarEdgeEquiv hfull).symm
    (presentation.topEdgeAtSlot 0)
  let topOneStar := (definition73FullStarEdgeEquiv hfull).symm
    (presentation.topEdgeAtSlot 1)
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
  have top_zero_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 topZeroStar =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero]
  have top_one_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 topOneStar =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).2 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one]
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  let shift (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₁ v₂ : Velocity d) (slot : Fin 4) : Position d :=
    if slot = 0 then 0 else
    if slot = 1 then time • (v₁ - v₂) - epsilon • (omega : Velocity d) else
    match M.atomKind atom with
    | .C => if slot = 2 then
        time • (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d))
      else time • ((v₁ - v₂) -
        ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) -
          epsilon • (omega : Velocity d)
    | .O => if slot = 2 then 0 else
        time • (v₁ - v₂) - epsilon • (omega : Velocity d)
  have position_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      ((input time omega x₁ v₁ v₂).1
        ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 =
        x₁ + shift time omega v₁ v₂ i := by
    have positionsC := ActualAngularPositionTubeReadbacks.serialOutput_C_angular_positions
      he (x₁, v₁) time omega v₂
    have positionsO := ActualVelocityPairReadbacks.serialOutput_O_angular_nonserial_velocity_pairs
      epsilon (x₁, v₁) time omega v₂
    cases kind : M.atomKind atom with
    | C =>
        fin_cases i
        · change ((input time omega x₁ v₁ v₂).1 firstStar).1 = _
          rw [first_read]
          simp [shift]
        · change ((input time omega x₁ v₁ v₂).1 secondStar).1 = _
          rw [second_read]
          simp [shift, sub_eq_add_neg, add_assoc]
        · change ((input time omega x₁ v₁ v₂).1 topZeroStar).1 = _
          rw [top_zero_read, kind, positionsC.1]
          simp [shift, kind]
        · change ((input time omega x₁ v₁ v₂).1 topOneStar).1 = _
          rw [top_one_read, kind, positionsC.2]
          simp [shift, kind, sub_eq_add_neg, add_assoc]
    | O =>
        fin_cases i
        · change ((input time omega x₁ v₁ v₂).1 firstStar).1 = _
          rw [first_read]
          simp [shift]
        · change ((input time omega x₁ v₁ v₂).1 secondStar).1 = _
          rw [second_read]
          simp [shift, sub_eq_add_neg, add_assoc]
        · change ((input time omega x₁ v₁ v₂).1 topZeroStar).1 = _
          rw [top_zero_read, kind, positionsO.1]
          simp [shift, kind]
        · change ((input time omega x₁ v₁ v₂).1 topOneStar).1 = _
          rw [top_one_read, kind, positionsO.2.1]
          simp [shift, kind, sub_eq_add_neg, add_assoc]
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d)
      (nonzero : Q (input time omega x₁ v₁ v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ v₁ ∈ Metric.closedBall 0 R ∧
        v₂ ∈ Metric.closedBall 0 R ∧
        x₁ ∈ Metric.closedBall (xstar - shift time omega v₁ v₂ i) rho := by
    have h := support (input time omega x₁ v₁ v₂) nonzero
    change (input time omega x₁ v₁ v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega x₁ v₁ v₂).1 secondStar).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega x₁ v₁ v₂).1
        ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xstar‖ ≤ rho at h
    simp only [time_read, first_read, second_read, position_read] at h
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have difference : x₁ - (xstar - shift time omega v₁ v₂ i) =
        (x₁ + shift time omega v₁ v₂ i) - xstar := by abel
    rw [difference]
    exact h.2.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let Vrho : ℝ≥0∞ := volume (Metric.closedBall (0 : Position d) rho)
  let VR : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let box (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₁ v₂ : Velocity d) (x₁ : Position d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if v₁ ∈ Metric.closedBall 0 R then
        if v₂ ∈ Metric.closedBall 0 R then
          if x₁ ∈ Metric.closedBall (xstar - shift time omega v₁ v₂ i) rho then C else 0
        else 0
      else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₁ v₂ : Velocity d) (x₁ : Position d) :
      ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)| ≤ box time omega v₁ v₂ x₁ := by
    by_cases nonzero : Q (input time omega x₁ v₁ v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hv₁, hv₂, hx⟩ := original_support time omega x₁ v₁ v₂ nonzero
      have speed₁ : ‖v₁‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have speed₂ : ‖v₂‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖v₁‖ + ‖v₂‖ := negative_flux_le_speed_sum v₁ v₂ omega
          _ ≤ R + R := add_le_add speed₁ speed₂
          _ = 2 * R := (two_mul R).symm
      rw [show box time omega v₁ v₂ x₁ = C by
        simp only [box, ite_eq_left ht, ite_eq_left hv₁, ite_eq_left hv₂, ite_eq_left hx]]
      calc
        _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega x₁ v₁ v₂)))
        _ = C := mul_comm _ _
  have translated_volume (center : Position d) :
      volume (Metric.closedBall center rho) = Vrho :=
    Measure.addHaar_closedBall_center (volume : Measure (Position d)) center rho
  have position_integral (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₁ v₂ : Velocity d) :
      (∫⁻ x₁ : Position d, box time omega v₁ v₂ x₁ ∂volume) =
      if time ∈ Set.Icc a b then
        if v₁ ∈ Metric.closedBall 0 R then
          if v₂ ∈ Metric.closedBall 0 R then C * Vrho else 0
        else 0
      else 0 := by
    simp only [box, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, translated_volume]
  have velocity_integral (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d, ∫⁻ x₁ : Position d,
        box time omega v₁ v₂ x₁ ∂volume ∂volume ∂volume) =
      if time ∈ Set.Icc a b then C * Vrho * VR * VR else 0 := by
    simp only [position_integral, lintegral_const_if,
      lintegral_if_mem_const _ _ measurableSet_closedBall, VR]
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ * Vrho * VR * VR
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d, ∫⁻ x₁ : Position d,
          box time omega v₁ v₂ x₁
        ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) = K := by
    simp only [velocity_integral, lintegral_const]
    calc
      _ = (C * Vrho * VR * VR * HardSphere.collisionSphereMeasure d Set.univ) *
          volume (Set.Icc a b) := by
        convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
          measurableSet_Icc (C * Vrho * VR * VR *
            HardSphere.collisionSphereMeasure d Set.univ)) using 1
        apply lintegral_congr
        intro time
        split_ifs <;> simp
      _ = K := by dsimp only [K]; ac_rfl
  have lower_bound :
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K := by
    rw [fullRegularAssociatedLIntegral_eq_positionInner_angular
      hd schedule hpath hfull presentations one bottom_shape he hQ.abs.ennreal_ofReal]
    apply mul_le_mul_right
    change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      ∫⁻ v₁ : Velocity d, ∫⁻ v₂ : Velocity d, ∫⁻ x₁ : Position d,
        ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)|
        ∂volume ∂volume ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ K
    rw [← box_integral]
    exact lintegral_mono fun time => lintegral_mono fun omega =>
      lintegral_mono fun v₁ => lintegral_mono fun v₂ =>
        lintegral_mono fun x₁ => pointwise time omega v₁ v₂ x₁
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have position_finite : Vrho ≠ ∞ := measure_closedBall_lt_top.ne
  have velocity_finite : VR ≠ ∞ := measure_closedBall_lt_top.ne
  have K_finite : K ≠ ∞ := by
    dsimp only [K, C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top) interval_finite)
            (measure_ne_top _ _)) position_finite) velocity_finite) velocity_finite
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
      simp only [K, C, Vrho, VR, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR),
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg he.le _))]
      ring

end

end Boltzmann.Molecule.ActualFullExternalPositionGain
