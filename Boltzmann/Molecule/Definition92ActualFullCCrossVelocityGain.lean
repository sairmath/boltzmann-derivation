module

public import Boltzmann.Molecule.Definition92ActualFullFirstPhaseAngularSlice
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition92ActualVelocityPairReadbacks
public import Boltzmann.HardSphere.PerpendicularVelocityVolume

/-!
# Original full-source C cross-pair velocity gain

Locked arXiv:2408.07818v3, full formula (9.6)
and the perpendicular case of (9.21) in Proposition 9.2(2), complete
printed pages 75--78. On the actual positive-epsilon angular input, both
literal C gaps {1,4} and {2,3} equal the perpendicular relative norm.
Thus their disjunction has one common cylinder majorant, without a
union-bound factor. Both incoming speed bounds are used only where the
SAME original full-source test is nonzero, giving collision flux at most
2R. The original first position and velocity remain integrated variables.

The uniform ordinary-volume cylinder estimate is applied separately at
each actual first velocity and normal; no measurable choice of rotation
is used. The original full carrier, flags, star readers, clock and test
are unchanged. Exactly one inverse epsilon power remains. Finiteness of
the normalized norm implies genuine unscaled-source integrability before
the signed bound. No source identity, L1 or incoming delta-ball premise
is imposed. Positive dimension suffices for this finite bound; a small
perpendicular gain needs dimension at least two and is separate. This is
not the full logarithmic consumer, other fixed orientations, unrestricted
Delta, or complete Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullCCrossVelocityGain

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

private theorem negative_flux_le_speed_sum {d : ℕ}
    (v₁ v₂ : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ ‖v₁‖ + ‖v₂‖ := by
  have inner_bound : |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ| ≤ ‖v₁ - v₂‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (v₁ - v₂) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
    (norm_sub_le v₁ v₂)

/-- Either literal C cross pair gives the SAME original full-source
perpendicular-cylinder bound, actual unscaled L1 and signed estimate.
The disjunction is reduced pointwise on the actual angular source. -/
theorem fullRegularAssociated_bound_of_original_C_cross_velocity_support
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
    (B a b S R delta : ℝ) (x₀ : Position d)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).1 ∈ Metric.closedBall x₀ S ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          0))).2 ∈ Metric.closedBall 0 R ∧
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm
        ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
          1))).2 ∈ Metric.closedBall 0 R ∧
      (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            0))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            1))).2‖ ≤ delta ∨
       ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot
            1))).2 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot
            0))).2‖ ≤ delta)) :
    let K : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R) *
      volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ *
      (ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1)) *
      volume (Metric.closedBall x₀ S) *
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
        (2 * R) * (2 * delta) ^ (d - 1) *
        (volume (Metric.closedBall x₀ S)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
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
        (definition73SerialOutput .C epsilon
          (time, ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))).1 := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_zero, kind]
  have top_one_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 topOneStar =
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
        v₁ ∈ Metric.closedBall 0 R ∧ v₂ ∈ Metric.closedBall 0 R ∧
        ‖(v₁ - v₂) -
          ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta := by
    have h := support (input time omega x₁ v₁ v₂) nonzero
    change (input time omega x₁ v₁ v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).1 ∈ Metric.closedBall x₀ S ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega x₁ v₁ v₂).1 secondStar).2 ∈ Metric.closedBall 0 R ∧
      (‖((input time omega x₁ v₁ v₂).1 firstStar).2 -
          ((input time omega x₁ v₁ v₂).1 topOneStar).2‖ ≤ delta ∨
        ‖((input time omega x₁ v₁ v₂).1 secondStar).2 -
          ((input time omega x₁ v₁ v₂).1 topZeroStar).2‖ ≤ delta) at h
    simp only [time_read, first_read, second_read, top_zero_read, top_one_read] at h
    have pairs := ActualVelocityPairReadbacks.serialOutput_C_angular_remaining_velocity_pairs
      he (x₁, v₁) time omega v₂
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    rcases h.2.2.2.2 with close | close
    · exact (pairs.1.symm.trans pairs.2.1).symm.le.trans close
    · exact pairs.2.1.symm.le.trans close
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let V : ℝ≥0∞ := ENNReal.ofReal (2 * R) *
    ENNReal.ofReal (2 * delta) ^ (d - 1)
  let region (v₁ : Velocity d) (omega : HardSphere.CollisionNormal d) : Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧
      ‖(v₁ - v₂) -
        ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ ≤ delta}
  have region_measurable (v₁ : Velocity d) (omega : HardSphere.CollisionNormal d) :
      MeasurableSet (region v₁ omega) := by
    have perpendicular_continuous : Continuous (fun v₂ : Velocity d =>
        ‖(v₁ - v₂) -
          ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖) := by
      fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le perpendicular_continuous.measurable measurable_const)
  have region_volume (v₁ : Velocity d) (omega : HardSphere.CollisionNormal d) :
      volume (region v₁ omega) ≤ V :=
    HardSphere.PerpendicularVelocityVolume.volume_perpendicular_velocity_le
      hd omega v₁ R delta hR hdelta
  let innerBox (v₁ : Velocity d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then
      if v₂ ∈ region v₁ omega then C else 0
    else 0
  let box (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) : ℝ≥0∞ :=
    if x₁ ∈ Metric.closedBall x₀ S then
      if v₁ ∈ Metric.closedBall 0 R then innerBox v₁ time omega v₂ else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)| ≤ box x₁ v₁ time omega v₂ := by
    by_cases nonzero : Q (input time omega x₁ v₁ v₂) = 0
    · simp only [nonzero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hx, hv₁, hv₂, close⟩ := original_support time omega x₁ v₁ v₂ nonzero
      have speed₁ : ‖v₁‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have speed₂ : ‖v₂‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖v₁‖ + ‖v₂‖ := negative_flux_le_speed_sum v₁ v₂ omega
          _ ≤ R + R := add_le_add speed₁ speed₂
          _ = 2 * R := (two_mul R).symm
      have member : v₂ ∈ region v₁ omega := ⟨speed₂, close⟩
      rw [show box x₁ v₁ time omega v₂ = C by
        simp only [box, innerBox, ite_eq_left hx, ite_eq_left hv₁, ite_eq_left ht, ite_eq_left member]]
      calc
        _ ≤ ENNReal.ofReal (2 * R) * ENNReal.ofReal B :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
            (ENNReal.ofReal_le_ofReal (bound (input time omega x₁ v₁ v₂)))
        _ = C := mul_comm _ _
  have velocity_integral (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, innerBox v₁ time omega v₂ ∂volume) ≤
        if time ∈ Set.Icc a b then C * V else 0 := by
    by_cases ht : time ∈ Set.Icc a b
    · simp only [innerBox, ite_eq_left ht]
      calc
        _ = C * volume (region v₁ omega) := by
          simpa only [Set.indicator_apply] using
            lintegral_indicator_const (μ := (volume : Measure (Velocity d)))
              (region_measurable v₁ omega) C
        _ ≤ C * V := mul_le_mul' le_rfl (region_volume v₁ omega)
    · simp only [innerBox, ite_eq_right ht, lintegral_zero]
      exact le_rfl
  have inner_integral_le (v₁ : Velocity d) :
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        innerBox v₁ time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤
      C * volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ * V := by
    calc
      _ ≤ ∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d,
          if time ∈ Set.Icc a b then C * V else 0
          ∂HardSphere.collisionSphereMeasure d ∂volume :=
        lintegral_mono fun time => lintegral_mono fun omega =>
          velocity_integral v₁ time omega
      _ = _ := by
        simp only [lintegral_const]
        calc
          _ = (C * V * HardSphere.collisionSphereMeasure d Set.univ) *
              volume (Set.Icc a b) := by
            convert (lintegral_if_mem_const (volume : Measure ℝ) (Set.Icc a b)
              measurableSet_Icc (C * V * HardSphere.collisionSphereMeasure d Set.univ)) using 1
            apply lintegral_congr
            intro time
            split_ifs <;> simp
          _ = _ := by ac_rfl
  let K : ℝ≥0∞ := C * volume (Set.Icc a b) *
    HardSphere.collisionSphereMeasure d Set.univ * V *
    volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R)
  have box_integral_le :
      (∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box x₁ v₁ time omega v₂
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume) ≤ K := by
    have major (x₁ : Position d) (v₁ : Velocity d) :
        (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box x₁ v₁ time omega v₂
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤
        if x₁ ∈ Metric.closedBall x₀ S then
          if v₁ ∈ Metric.closedBall 0 R then
            C * volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ * V
          else 0
        else 0 := by
      by_cases hx : x₁ ∈ Metric.closedBall x₀ S
      · by_cases hv : v₁ ∈ Metric.closedBall 0 R
        · simpa only [box, ite_eq_left hx, ite_eq_left hv] using inner_integral_le v₁
        · simp only [box, ite_eq_left hx, ite_eq_right hv, lintegral_zero]
          exact le_rfl
      · simp only [box, ite_eq_right hx, lintegral_zero]
        exact le_rfl
    calc
      _ ≤ ∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
          if x₁ ∈ Metric.closedBall x₀ S then
            if v₁ ∈ Metric.closedBall 0 R then
              C * volume (Set.Icc a b) * HardSphere.collisionSphereMeasure d Set.univ * V
            else 0
          else 0 ∂volume ∂volume :=
        lintegral_mono fun x₁ => lintegral_mono fun v₁ => major x₁ v₁
      _ = K := by
        simp only [lintegral_const_if,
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
    exact (lintegral_mono fun x₁ => lintegral_mono fun v₁ =>
      lintegral_mono fun time => lintegral_mono fun omega =>
        lintegral_mono fun v₂ => pointwise time omega x₁ v₁ v₂).trans box_integral_le
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have cylinder_finite : V ≠ ∞ := by
    dsimp only [V]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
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
            (measure_ne_top _ _)) cylinder_finite) position_finite) velocity_finite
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
      simp only [K, C, V, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hB,
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR),
        ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdelta),
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg he.le _))]
      ring

end

end Boltzmann.Molecule.ActualFullCCrossVelocityGain
