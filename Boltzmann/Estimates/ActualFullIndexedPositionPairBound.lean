module

public import Boltzmann.Molecule.Definition92ActualFullFirstPhaseAngularSlice
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition92AngularPositionPairConstraints
public import Boltzmann.HardSphere.PositionTubeVelocitySlices
public import Boltzmann.HardSphere.SignedTimeSliceIntegral
public import Boltzmann.Estimates.LinearVelocitySliceCoefficients

/-!
# Every legal original full-source position pair

Locked arXiv:2408.07818v3, equations (9.1), (9.6),
and the pair-position case of Proposition 9.2(2), printed pages 75--78.
The original full one-atom angular formula is used directly, with the first
incoming position and velocity outside the time/normal/second-velocity
integral. No end is retagged and no conditional source law is assumed.

A deterministic classification of the literal ordered four-slot pair
selects its full, normal, or perpendicular relative-velocity tube. The
maximum of the three proved slice coefficients bounds that ONE tube;
there is no union bound or multiplicity factor. All cases use the honest
common radius abs epsilon+rho, including the normal cases. The original
test, first-position box, both incoming speed boxes, signed clock, flags,
and full-star readers remain unchanged. Zero time is handled by the near
region; division by time occurs only outside a strictly positive cutoff.

The finite normalized norm bound implies actual unscaled-source L1 and
the signed estimate. The statement is pointwise in Q's support and does
not assert ambient-AE transfer, other fixed orientations, unrestricted
Delta, or complete Proposition 9.2. Dimension at least two is retained
for the perpendicular linear-width estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullIndexedPositionPairBound

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualFullFirstPhaseAngularSlice
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private def pairDirection {d : ℕ} (kind : AtomKind) (i j : Fin 4)
    (omega : HardSphere.CollisionNormal d) (u : Velocity d) : Velocity d :=
  if kind = .C ∧ i.val + j.val = 3 then
    u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  else if kind = .C ∧ (i.val + j.val = 2 ∨ i.val + j.val = 4) then
    ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  else u

private theorem angular_pair_tube
    {d : ℕ} (kind : AtomKind) (i j : Fin 4) (hij : i ≠ j)
    (hlegal : kind = .O → ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    {epsilon : ℝ} (he : 0 < epsilon) (z₁ : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) (rho : ℝ) :
    let z₂ : PhasePoint d :=
      (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
    let phase : Fin 4 → PhasePoint d :=
      Fin.append (definition73PhasePairAtSlot (z₁, z₂)) (definition73PhasePairAtSlot q)
    ‖(phase i).1 - (phase j).1‖ ≤ rho →
      ‖time • pairDirection kind i j omega (z₁.2 - v₂)‖ ≤ |epsilon| + rho := by
  let z₂ : PhasePoint d :=
    (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let q := definition73SerialOutput kind epsilon (time, (z₁, z₂))
  change ‖((Fin.append (definition73PhasePairAtSlot (z₁, z₂))
    (definition73PhasePairAtSlot q)) i).1 -
    ((Fin.append (definition73PhasePairAtSlot (z₁, z₂))
      (definition73PhasePairAtSlot q)) j).1‖ ≤ rho → _
  intro close
  cases kind with
  | C =>
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ :=
        AngularPositionPairConstraints.serialOutput_C_angular_position_pair_constraints
          he z₁ time omega v₂ rho
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · change ‖z₁.1 - z₂.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h01 close
      · change ‖z₁.1 - q.1.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs,
          HardSphere.CollisionNormal.norm_coe] using h02 close
      · change ‖z₁.1 - q.2.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h03 close
      · change ‖z₂.1 - z₁.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h01 close
      · change ‖z₂.1 - q.1.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h12 close
      · change ‖z₂.1 - q.2.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs,
          HardSphere.CollisionNormal.norm_coe] using h13 close
      · change ‖q.1.1 - z₁.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs,
          HardSphere.CollisionNormal.norm_coe] using h02 close
      · change ‖q.1.1 - z₂.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h12 close
      · change ‖q.1.1 - q.2.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h23 close
      · change ‖q.2.1 - z₁.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h03 close
      · change ‖q.2.1 - z₂.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs,
          HardSphere.CollisionNormal.norm_coe] using h13 close
      · change ‖q.2.1 - q.1.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h23 close
  | O =>
      obtain ⟨h01, h03, h12, h23⟩ :=
        AngularPositionPairConstraints.serialOutput_O_angular_position_pair_constraints
          epsilon z₁ time omega v₂ rho
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · change ‖z₁.1 - z₂.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h01 close
      · exact ((hlegal rfl).1 (by decide)).elim
      · change ‖z₁.1 - q.2.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h03 close
      · change ‖z₂.1 - z₁.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h01 close
      · change ‖z₂.1 - q.1.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h12 close
      · exact ((hlegal rfl).2 (by decide)).elim
      · exact ((hlegal rfl).1 (by decide)).elim
      · change ‖q.1.1 - z₂.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h12 close
      · change ‖q.1.1 - q.2.1‖ ≤ rho at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h23 close
      · change ‖q.2.1 - z₁.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h03 close
      · exact ((hlegal rfl).2 (by decide)).elim
      · change ‖q.2.1 - q.1.1‖ ≤ rho at close
        rw [norm_sub_rev] at close
        simpa [pairDirection, norm_smul, Real.norm_eq_abs] using h23 close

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

/-- Every legal literal ordered position pair has one common finite full-source
bound, with actual unscaled L1 and the SAME original signed test integral. -/
theorem fullRegularAssociated_bound_of_original_indexed_position_pair_support
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (hfull : M.IsFull)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B a b S R rho r : ℝ) (x₀ : Position d)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hrho : 0 ≤ rho)
    (hr : 0 < r) (hrOne : r ≤ 1) (hscale : |epsilon| + rho ≤ 2 * r)
    (bound : ∀ input, |Q input| ≤ B)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ input, Q input ≠ 0 →
        input.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) ∈ Set.Icc a b ∧
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          (presentation.bottomEdgeAtSlot 0))).1 ∈ Metric.closedBall x₀ S ∧
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          (presentation.bottomEdgeAtSlot 0))).2 ∈ Metric.closedBall 0 R ∧
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm
          (presentation.bottomEdgeAtSlot 1))).2 ∈ Metric.closedBall 0 R ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤ rho) :
    let h := |epsilon| + rho
    let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
    let V : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    let Afull : ℝ≥0∞ := Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)
    let Anormal : ℝ≥0∞ := (2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)
    let Aperp : ℝ≥0∞ := ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)
    let Amax := max Afull (max Anormal Aperp)
    let A : ℝ≥0∞ := C * HardSphere.collisionSphereMeasure d Set.univ * Amax
    let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
      ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
        (A * ENNReal.ofReal (4 * h)) +
      A * ENNReal.ofReal h * volume (Set.Icc a b)
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K *
        volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R) ∧
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
      (epsilon ^ (d - 1))⁻¹ * K.toReal *
        (volume (Metric.closedBall x₀ S)).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal := by
  have hd : 0 < d := by omega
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
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ first.1 first.2]
    exact first_seed _
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).1 secondStar =
        (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ second.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath _ _ second.1 second.2]
    exact second_seed _
  have slot_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) (slot : Fin 4) :
      (input time omega x₁ v₁ v₂).1
          ((definition73FullStarEdgeEquiv hfull).symm (edge slot)) =
        (Fin.append
          (definition73PhasePairAtSlot ((x₁, v₁),
            (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))
          (definition73PhasePairAtSlot
            (definition73SerialOutput (M.atomKind atom) epsilon
              (time, ((x₁, v₁),
                (x₁ + time • (v₁ - v₂) - epsilon • (omega : Velocity d), v₂)))))) slot := by
    fin_cases slot
    · exact first_read time omega x₁ v₁ v₂
    · exact second_read time omega x₁ v₁ v₂
    · change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 0) = _
      rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
        definition73PhasePairAtSlot_zero]
      rfl
    · change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
      rw [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
        definition73PhasePairAtSlot_one]
      rfl
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      (input time omega x₁ v₁ v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  let h := |epsilon| + rho
  have hh : 0 ≤ h := add_nonneg (abs_nonneg _) hrho
  have original_support (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d)
      (nonzero : Q (input time omega x₁ v₁ v₂) ≠ 0) :
      time ∈ Set.Icc a b ∧ x₁ ∈ Metric.closedBall x₀ S ∧
        v₁ ∈ Metric.closedBall 0 R ∧ v₂ ∈ Metric.closedBall 0 R ∧
        ‖time • pairDirection (M.atomKind atom) i j omega (v₁ - v₂)‖ ≤ h := by
    have original := support (input time omega x₁ v₁ v₂) nonzero
    change (input time omega x₁ v₁ v₂).2 atom ∈ Set.Icc a b ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).1 ∈ Metric.closedBall x₀ S ∧
      ((input time omega x₁ v₁ v₂).1 firstStar).2 ∈ Metric.closedBall 0 R ∧
      ((input time omega x₁ v₁ v₂).1 secondStar).2 ∈ Metric.closedBall 0 R ∧
      ‖((input time omega x₁ v₁ v₂).1
          ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
        ((input time omega x₁ v₁ v₂).1
          ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤ rho at original
    rw [time_read, first_read, second_read] at original
    refine ⟨original.1, original.2.1, original.2.2.1, original.2.2.2.1, ?_⟩
    apply angular_pair_tube (M.atomKind atom) i j hij hlegal he (x₁, v₁) time omega v₂ rho
    simpa only [slot_read] using original.2.2.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal B * ENNReal.ofReal (2 * R)
  let sigma := HardSphere.collisionSphereMeasure d Set.univ
  let V : ℝ≥0∞ := C * sigma * volume (Metric.closedBall (0 : Velocity d) R)
  let Afull : ℝ≥0∞ := Estimates.euclideanBallVolumeConstant d * (2 : ℝ≥0∞) ^ (d - 1)
  let Anormal : ℝ≥0∞ := (2 : ℝ≥0∞) * ENNReal.ofReal (2 * R) ^ (d - 1)
  let Aperp : ℝ≥0∞ := ENNReal.ofReal (2 * R) * (2 : ℝ≥0∞) ^ (2 * d - 3)
  let Amax := max Afull (max Anormal Aperp)
  let A : ℝ≥0∞ := C * sigma * Amax
  let region (v₁ : Velocity d) (time : ℝ) (omega : HardSphere.CollisionNormal d) :
      Set (Velocity d) :=
    {v₂ | ‖v₂‖ ≤ R ∧ ‖time • pairDirection (M.atomKind atom) i j omega (v₁ - v₂)‖ ≤ h}
  have region_measurable (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) : MeasurableSet (region v₁ time omega) := by
    have tube_continuous : Continuous (fun v₂ : Velocity d =>
        ‖time • pairDirection (M.atomKind atom) i j omega (v₁ - v₂)‖) := by
      unfold pairDirection
      split_ifs <;> fun_prop
    exact (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le tube_continuous.measurable measurable_const)
  have region_ball (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) :
      volume (region v₁ time omega) ≤ volume (Metric.closedBall (0 : Velocity d) R) := by
    apply measure_mono
    intro v₂ member
    simpa only [Metric.mem_closedBall, dist_zero_right] using member.1
  have region_slice (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (away : r ≤ |time|) :
      volume (region v₁ time omega) ≤ Amax * ENNReal.ofReal (h / |time|) := by
    have abspos : 0 < |time| := hr.trans_le away
    have time_ne : time ≠ 0 := abs_pos.mp abspos
    have width_nonneg : 0 ≤ h / |time| := div_nonneg hh (abs_nonneg _)
    have width_two : h / |time| ≤ 2 := by
      apply (div_le_iff₀ abspos).mpr
      exact hscale.trans (mul_le_mul_of_nonneg_left away (by norm_num))
    have unscale (v₂ : Velocity d) (member : v₂ ∈ region v₁ time omega) :
        ‖pairDirection (M.atomKind atom) i j omega (v₁ - v₂)‖ ≤ h / |time| := by
      apply (le_div_iff₀ abspos).mpr
      calc
        _ = |time| * ‖pairDirection (M.atomKind atom) i j omega (v₁ - v₂)‖ := mul_comm _ _
        _ = ‖time • pairDirection (M.atomKind atom) i j omega (v₁ - v₂)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ h := member.2
    by_cases cross : M.atomKind atom = .C ∧ i.val + j.val = 3
    · have contained : region v₁ time omega ⊆
          {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
            ‖(v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
              (omega : Velocity d)‖ ≤ h / |time|} := by
        intro v₂ member
        exact ⟨member.1, by simpa only [pairDirection, ite_eq_left cross] using unscale v₂ member⟩
      exact ((measure_mono contained).trans
        (Estimates.LinearVelocitySliceCoefficients.volume_perpendicular_velocity_le_linear
          hd2 omega v₁ R (h / |time|) hR width_nonneg width_two)).trans
        (mul_le_mul' ((le_max_right Anormal Aperp).trans (le_max_right Afull _)) le_rfl)
    · by_cases normal : M.atomKind atom = .C ∧ (i.val + j.val = 2 ∨ i.val + j.val = 4)
      · have contained : region v₁ time omega ⊆
            {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
              |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - 0| ≤ h / |time|} := by
          intro v₂ member
          refine ⟨member.1, ?_⟩
          simpa only [pairDirection, ite_eq_right cross, ite_eq_left normal, norm_smul,
            Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one, sub_zero]
            using unscale v₂ member
        exact ((measure_mono contained).trans
          (Estimates.LinearVelocitySliceCoefficients.volume_shifted_normal_velocity_le_linear
            hd omega v₁ 0 R (h / |time|) hR width_nonneg)).trans
          (mul_le_mul' ((le_max_left Anormal Aperp).trans (le_max_right Afull _)) le_rfl)
      · have full_region : region v₁ time omega =
            {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ‖(0 : Velocity d) + time • (v₁ - v₂)‖ ≤ h} := by
          ext v₂
          simp only [region, Set.mem_ofPred_eq, pairDirection, ite_eq_right cross,
            ite_eq_right normal, zero_add]
        rw [full_region]
        exact ((HardSphere.PositionTubeVelocitySlices.volume_full_position_tube_le
          v₁ 0 time R h time_ne).trans
          (Estimates.LinearVelocitySliceCoefficients.volume_closedBall_le_linear
            hd 0 (h / |time|) width_nonneg width_two)).trans
          (mul_le_mul' (le_max_left Afull (max Anormal Aperp)) le_rfl)
  let f (v₁ : Velocity d) (time : ℝ) : ℝ≥0∞ :=
    ∫⁻ omega : HardSphere.CollisionNormal d, C * volume (region v₁ time omega)
      ∂HardSphere.collisionSphereMeasure d
  have near_bound (v₁ : Velocity d) (time : ℝ) (_near : |time| ≤ r) : f v₁ time ≤ V := by
    calc
      _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d,
          C * volume (Metric.closedBall (0 : Velocity d) R)
          ∂HardSphere.collisionSphereMeasure d :=
        lintegral_mono fun omega => mul_le_mul' le_rfl (region_ball v₁ time omega)
      _ = V := by rw [lintegral_const]; dsimp only [V, sigma]; ac_rfl
  have slice_bound (v₁ : Velocity d) (time : ℝ) (away : r ≤ |time|) :
      f v₁ time ≤ A * ENNReal.ofReal (h / |time|) := by
    calc
      _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d,
          C * (Amax * ENNReal.ofReal (h / |time|))
          ∂HardSphere.collisionSphereMeasure d :=
        lintegral_mono fun omega => mul_le_mul' le_rfl (region_slice v₁ time omega away)
      _ = A * ENNReal.ofReal (h / |time|) := by
        rw [lintegral_const]; dsimp only [A, sigma]; ac_rfl
  let K : ℝ≥0∞ := V * ENNReal.ofReal (2 * r) +
    ENNReal.ofReal (1 + |Real.log r| / Real.log 2) *
      (A * ENNReal.ofReal (4 * h)) +
    A * ENNReal.ofReal h * volume (Set.Icc a b)
  have time_bound (v₁ : Velocity d) : (∫⁻ time in Set.Icc a b, f v₁ time) ≤ K :=
    HardSphere.SignedTimeSliceIntegral.lintegral_le_logarithmic_signed_time_slices
      (f v₁) a b r h hr hrOne hh V A (near_bound v₁) (slice_bound v₁)
  let innerBox (v₁ : Velocity d) (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : ℝ≥0∞ :=
    if time ∈ Set.Icc a b then if v₂ ∈ region v₁ time omega then C else 0 else 0
  let box (x₁ : Position d) (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) : ℝ≥0∞ :=
    if x₁ ∈ Metric.closedBall x₀ S then
      if v₁ ∈ Metric.closedBall 0 R then innerBox v₁ time omega v₂ else 0
    else 0
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (x₁ : Position d) (v₁ v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)| ≤ box x₁ v₁ time omega v₂ := by
    by_cases zero : Q (input time omega x₁ v₁ v₂) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
      exact bot_le
    · obtain ⟨ht, hx, hv₁, hv₂, close⟩ := original_support time omega x₁ v₁ v₂ zero
      have speed₁ : ‖v₁‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₁
      have speed₂ : ‖v₂‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv₂
      have flux : -min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0 ≤ 2 * R := by
        calc
          _ ≤ ‖v₁‖ + ‖v₂‖ := negative_flux_le_speed_sum v₁ v₂ omega
          _ ≤ R + R := add_le_add speed₁ speed₂
          _ = 2 * R := (two_mul R).symm
      have member : v₂ ∈ region v₁ time omega := ⟨speed₂, close⟩
      rw [show box x₁ v₁ time omega v₂ = C by
        simp only [box, innerBox, ite_eq_left hx, ite_eq_left hv₁, ite_eq_left ht, ite_eq_left member]]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (ENNReal.ofReal_le_ofReal (bound (input time omega x₁ v₁ v₂)))).trans_eq (mul_comm _ _)
  have velocity_integral (v₁ : Velocity d) (time : ℝ)
      (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v₂ : Velocity d, innerBox v₁ time omega v₂ ∂volume) =
        if time ∈ Set.Icc a b then C * volume (region v₁ time omega) else 0 := by
    by_cases ht : time ∈ Set.Icc a b
    · simp only [innerBox, ite_eq_left ht]
      convert lintegral_if_mem_const (volume : Measure (Velocity d))
        (region v₁ time omega) (region_measurable v₁ time omega) C using 1
      apply lintegral_congr
      intro v₂
      split_ifs <;> rfl
    · simp only [innerBox, ite_eq_right ht, lintegral_zero]
  have inner_integral_le (v₁ : Velocity d) :
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        innerBox v₁ time omega v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ K := by
    calc
      _ = ∫⁻ time : ℝ, if time ∈ Set.Icc a b then f v₁ time else 0 := by
        simp_rw [velocity_integral]
        apply lintegral_congr
        intro time
        by_cases ht : time ∈ Set.Icc a b
        · simp only [ite_eq_left ht, f]
        · simp only [ite_eq_right ht, lintegral_zero]
      _ = ∫⁻ time in Set.Icc a b, f v₁ time := by
        simpa only [Set.indicator_apply] using
          lintegral_indicator (μ := (volume : Measure ℝ)) measurableSet_Icc (f v₁)
      _ ≤ K := time_bound v₁
  have box_integral_le :
      (∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box x₁ v₁ time omega v₂
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume) ≤
        K * volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R) := by
    have major (x₁ : Position d) (v₁ : Velocity d) :
        (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
          box x₁ v₁ time omega v₂
          ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤
        if x₁ ∈ Metric.closedBall x₀ S then
          if v₁ ∈ Metric.closedBall 0 R then K else 0 else 0 := by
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
            if v₁ ∈ Metric.closedBall 0 R then K else 0 else 0 ∂volume ∂volume :=
        lintegral_mono fun x₁ => lintegral_mono fun v₁ => major x₁ v₁
      _ = _ := by
        simp only [lintegral_const_if,
          lintegral_if_mem_const _ _ measurableSet_closedBall]
        ac_rfl
  have lower_bound :
      schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
        (fun input => ENNReal.ofReal |Q input|) ≤
      ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K *
        volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R) := by
    rw [fullRegularAssociatedLIntegral_eq_firstPhase_angular
      hd schedule hpath hfull presentations one bottom_shape he hQ.abs.ennreal_ofReal]
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_right
    change (∫⁻ x₁ : Position d, ∫⁻ v₁ : Velocity d,
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          ENNReal.ofReal |Q (input time omega x₁ v₁ v₂)|
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume ∂volume ∂volume) ≤
        K * (volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R))
    exact ((lintegral_mono fun x₁ => lintegral_mono fun v₁ =>
      lintegral_mono fun time => lintegral_mono fun omega =>
        lintegral_mono fun v₂ => pointwise time omega x₁ v₁ v₂).trans box_integral_le).trans_eq
          (mul_assoc _ _ _)
  have interval_finite : volume (Set.Icc a b) ≠ ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have C_finite : C ≠ ∞ := by
    change ENNReal.ofReal B * ENNReal.ofReal (2 * R) ≠ ∞
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_ne_top
  have sigma_finite : sigma ≠ ∞ := measure_ne_top _ _
  have velocity_finite : volume (Metric.closedBall (0 : Velocity d) R) ≠ ∞ :=
    measure_closedBall_lt_top.ne
  have position_finite : volume (Metric.closedBall x₀ S) ≠ ∞ := measure_closedBall_lt_top.ne
  have V_finite : V ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite) velocity_finite
  have Afull_finite : Afull ≠ ∞ := by
    dsimp only [Afull, Estimates.euclideanBallVolumeConstant]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))
  have Anormal_finite : Anormal ≠ ∞ := by
    dsimp only [Anormal]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have Aperp_finite : Aperp ≠ ∞ := by
    dsimp only [Aperp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))
  have Amax_finite : Amax ≠ ∞ :=
    (max_lt (lt_top_iff_ne_top.mpr Afull_finite)
      (max_lt (lt_top_iff_ne_top.mpr Anormal_finite)
        (lt_top_iff_ne_top.mpr Aperp_finite))).ne
  have A_finite : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top C_finite sigma_finite) Amax_finite
  have K_finite : K ≠ ∞ := by
    dsimp only [K]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top V_finite ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top A_finite ENNReal.ofReal_ne_top) interval_finite⟩
  have upper_finite : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K *
      volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K_finite) position_finite)
      velocity_finite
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
    _ ≤ (ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) * K *
        volume (Metric.closedBall x₀ S) * volume (Metric.closedBall (0 : Velocity d) R)).toReal :=
      ENNReal.toReal_mono upper_finite lower_bound
    _ = _ := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg he.le _))]

end

end Boltzmann.Molecule.ActualFullIndexedPositionPairBound
