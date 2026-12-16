module

public import Boltzmann.Molecule.ActualOCompositeWeakEvent
public import Boltzmann.Estimates.ActualIncomingVelocityLogGain
public import Boltzmann.Estimates.ActualRemainingVelocityLogGain
public import Boltzmann.Estimates.ActualOneFixedTimeLogGain
public import Boltzmann.Estimates.ActualIndexedExternalPositionLogGain
public import Boltzmann.Estimates.ActualIndexedPositionPairLogGain

/-!
# The actual legal one-O-atom composite (9.14) gain


Locked Proposition9.2(1)/(9.14)--(9.15), printed77--78. Ten positive
observables dominate the SAME signed test on the original legal event.
Both velocity and position pairs omit the two unordered serial pairs;
external positions omit bottom0 and top0. The existing actual O-cross
provider handles its two alternatives inside one test, so there are ten,
not eleven, pieces. No C weak-velocity event is substituted for this event.

All actual source L1 conclusions are derived before finite domination.
The full original D, all phase boxes, retained bottom0 kernel, arbitrary
fixed tuple and associated-epsilon normalization are unchanged. The
threshold depends only on d and fixed tau, before free upsilon, every
fixed tuple/center, REAL Cx/Cv and Q/B. The complete maximum of the time,
velocity and position exponents is used even for negative Cv; a further
log power absorbs ten. No source finiteness, input L1, disjointness,
globally selected witness, ambient trace or full-paper closure is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOCompositeWeakEventGain

open MeasureTheory RetainedFixedBottomDisintegration ActualOCompositeWeakEvent

noncomputable section

/-- A common fixed-dimension/fixed-width threshold for every actual piece. -/
def thresholdCoefficient (d : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let full := sigma * c *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let normal := sigma *
    (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let perpendicular := sigma *
    (4 * c + (2 : ℝ) ^ (2 * d - 1) *
      (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  max 10 (max ((tau.1 : ℝ) * sigma * c)
    (max (4 * sigma * c) (max full (max normal perpendicular))))

private theorem integrable_cover_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (event : Set α) (measurableEvent : MeasurableSet event)
    (pieces : Fin 10 → Set α) (covered : event ⊆ ⋃ i, pieces i)
    (Q : α → ℝ) (measurableQ : Measurable Q) (c K : ℝ)
    (bounds : ∀ i, Integrable ((pieces i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (pieces i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable (event.indicator Q) μ ∧
      |c * ∫ x, event.indicator Q x ∂μ| ≤ 10 * K := by
  classical
  let q : Fin 10 → α → ℝ := fun i => (pieces i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 10) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ pieces i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 10, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |event.indicator Q x| ≤ ∑ i : Fin 10, q i x := by
    by_cases member : x ∈ event
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (covered member)
      calc
        _ = q i x := by
          simp only [q, Set.indicator_of_mem member, Set.indicator_of_mem hi]
        _ ≤ _ := Finset.single_le_sum (fun j _ => nonnegative j x) (Finset.mem_univ i)
    · simpa only [Set.indicator_of_notMem member, abs_zero] using
        Finset.sum_nonneg (fun i _ => nonnegative i x)
  have integrableEvent : Integrable (event.indicator Q) μ :=
    sumIntegrable.mono' (measurableQ.indicator measurableEvent).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using domination x))
  refine ⟨integrableEvent, ?_⟩
  calc
    _ = |c| * |∫ x, event.indicator Q x ∂μ| := abs_mul _ _
    _ ≤ |c| * ∫ x, |event.indicator Q x| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg c)
    _ ≤ |c| * ∫ x, ∑ i : Fin 10, q i x ∂μ :=
      mul_le_mul_of_nonneg_left
        (integral_mono integrableEvent.abs sumIntegrable domination) (abs_nonneg c)
    _ = ∑ i : Fin 10, |c * ∫ x, q i x ∂μ| := by
      rw [integral_finsetSum Finset.univ (fun i _ => (bounds i).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (integral_nonneg (nonnegative i))]
    _ ≤ ∑ _i : Fin 10, K := Finset.sum_le_sum (fun i _ => (bounds i).2)
    _ = 10 * K := by simp

/-- The original composite event has actual retained-source L1 and an
epsilon gain without choosing any branch or incident edge pair globally.
Every supplied fixed tuple is allowed; all support exponents remain real. -/
theorem integrable_and_abs_normalizedIntegral_le_O_composite_event_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (tstar : ℝ) (center : Position d)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let E := event p (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) tstar center
    let source := retainedFixedBottomKernel schedule presentations epsilon fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
    Integrable (E.indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, E.indicator Q state ∂source| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^ (P + 1) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let edge : Fin 4 → M.Edge := Fin.append p.bottomEdgeAtSlot p.topEdgeAtSlot
  let E := event p (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) tstar center
  let pieces := pieceEvent p (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) tstar center
  let source := retainedFixedBottomKernel schedule presentations epsilon fixed
  let c := definition73AssociatedEpsilonFactor d M epsilon
  let L := |Real.log epsilon|
  let Pt := ((d : ℝ) + 1) * Cv + 1
  let Pv : ℝ := 1
  let Px := ((d : ℝ) + 1) * max 0 Cv + 2
  let P := max Pt (max Pv Px)
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let ball := (Estimates.euclideanBallVolumeConstant d).toReal
  let Kt := 4 * sigma * ball
  let Kv := (tau.1 : ℝ) * sigma * ball
  let full := sigma * ball *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let normal := sigma *
    (4 * ball + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let perpendicular := sigma *
    (4 * ball + (2 : ℝ) ^ (2 * d - 1) *
      (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let Kx := max full (max normal perpendicular)
  have coefficient : thresholdCoefficient d tau = max 10 (max Kv (max Kt Kx)) := rfl
  have ten_le : (10 : ℝ) ≤ thresholdCoefficient d tau := by
    rw [coefficient]
    exact le_max_left _ _
  have one_le : (1 : ℝ) ≤ thresholdCoefficient d tau :=
    (by norm_num : (1 : ℝ) ≤ 10).trans ten_le
  have velocity_le : Kv ≤ thresholdCoefficient d tau := by
    rw [coefficient]
    exact (le_max_left Kv _).trans (le_max_right 10 _)
  have time_le : Kt ≤ thresholdCoefficient d tau := by
    rw [coefficient]
    exact ((le_max_left Kt Kx).trans (le_max_right Kv _)).trans (le_max_right 10 _)
  have position_le : Kx ≤ thresholdCoefficient d tau := by
    rw [coefficient]
    exact ((le_max_right Kt Kx).trans (le_max_right Kv _)).trans (le_max_right 10 _)
  have smallVelocity : epsilon ≤ Real.exp (-(max 1 Kv)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le velocity_le)))
  have smallTime : epsilon ≤ Real.exp (-(max 1 Kt)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le time_le)))
  have smallPosition : epsilon ≤ Real.exp (-(max 1 Kx)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le position_le)))
  have logarithm : Real.log epsilon ≤ -thresholdCoefficient d tau :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have ten_le_L : (10 : ℝ) ≤ L := ten_le.trans
    ((by linarith : thresholdCoefficient d tau ≤ -Real.log epsilon).trans (neg_le_abs _))
  have one_le_L : (1 : ℝ) ≤ L := (by norm_num : (1 : ℝ) ≤ 10).trans ten_le_L
  have positiveL : 0 < L := zero_lt_one.trans_le one_le_L
  have power_le (exponent : ℝ) (h : exponent ≤ P) :
      epsilon ^ upsilon * B * L ^ exponent ≤ epsilon ^ upsilon * B * L ^ P :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_L h)
      (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
  have timePower := power_le Pt (le_max_left _ _)
  have velocityPower := power_le Pv ((le_max_left Pv Px).trans (le_max_right Pt _))
  have positionPower := power_le Px ((le_max_right Pv Px).trans (le_max_right Pt _))
  let q : Fin 10 → Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun i => (pieces i).indicator (fun state => |Q state|)
  have measurableq (i : Fin 10) : Measurable (q i) :=
    hQ.abs.indicator (measurableSet_pieceEvent p _ _ tstar center i)
  have boundq (i : Fin 10) (state) : |q i state| ≤ B := by
    by_cases member : state ∈ pieces i
    · simpa only [q, Set.indicator_of_mem member, abs_abs] using bound state
    · simpa only [q, Set.indicator_of_notMem member, abs_zero] using hB
  have supportq (i : Fin 10) (state) (nonzero : q i state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ original : M.Edge,
        ‖(state.1 original).1 - centers original‖ ≤ L ^ Cx ∧
        ‖(state.1 original).2‖ ≤ L ^ Cv) ∧ state ∈ pieces i := by
    have member : state ∈ pieces i := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have original : Q state ≠ 0 := by
      intro zero
      apply nonzero
      simp only [q, Set.indicator_of_mem member, zero, abs_zero]
    exact ⟨(support state original).1, (support state original).2, member⟩
  have time := ActualOneFixedTimeLogGain.integrable_and_abs_normalizedIntegral_le_time_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape
    layers tau he smallTime upsilon hupsilon fixed tstar Cx Cv centers
    (q 0) (measurableq 0) B hB (boundq 0) (supportq 0)
  have incoming := ActualIncomingVelocityLogGain.integrable_and_abs_normalizedIntegral_le_incoming_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape
    layers tau he smallVelocity upsilon hupsilon fixed Cx Cv centers
    (q 1) (measurableq 1) B hB (boundq 1) (supportq 1)
  have outgoing := ActualRemainingVelocityLogGain.integrable_and_abs_normalizedIntegral_le_outgoing_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape
    layers tau he smallVelocity upsilon hupsilon fixed Cx Cv centers
    (q 2) (measurableq 2) B hB (boundq 2) (supportq 2)
  have cross := ActualRemainingVelocityLogGain.integrable_and_abs_normalizedIntegral_le_O_cross_velocity_log
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape hO
    layers tau he smallVelocity upsilon hupsilon fixed Cx Cv centers
    (q 3) (measurableq 3) B hB (boundq 3) (supportq 3)
  have velocityToCommon :
      epsilon ^ upsilon * B * L ≤ epsilon ^ upsilon * B * L ^ P := by
    simpa only [Pv, Real.rpow_one] using velocityPower
  have external (i : Fin 4) (hi : i ≠ 0) (hi2 : i ≠ 2) (k : Fin 10)
      (read : ∀ state, state ∈ pieces k →
        ‖(state.1 (edge i)).1 - center‖ ≤ epsilon ^ (1 - upsilon)) :
      Integrable (q k) source ∧
        |c * ∫ state, q k state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    have gain :=
      ActualIndexedExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_indexed_external_position_log
        hd schedule hpath presentations one bottom_shape fixed_shape i hi
        (fun _ => hi2) layers tau he smallPosition
        upsilon hupsilon fixed Cx Cv centers center (q k) (measurableq k)
        B hB (boundq k) (fun state nonzero =>
          ⟨(supportq k state nonzero).1, (supportq k state nonzero).2.1,
            read state (supportq k state nonzero).2.2⟩)
    exact ⟨gain.1, gain.2.trans positionPower⟩
  have pair (i j : Fin 4) (different : i ≠ j)
      (legal : ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
        ({i, j} : Finset (Fin 4)) ≠ {1, 3}) (k : Fin 10)
      (read : ∀ state, state ∈ pieces k →
        ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)) :
      Integrable (q k) source ∧
        |c * ∫ state, q k state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    have gain :=
      ActualIndexedPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_indexed_position_pair_log
        hd schedule hpath presentations one bottom_shape fixed_shape i j different
        (fun _ => legal) layers tau he smallPosition
        upsilon hupsilon fixed Cx Cv centers (q k) (measurableq k)
        B hB (boundq k) (fun state nonzero =>
          ⟨(supportq k state nonzero).1, (supportq k state nonzero).2.1,
            read state (supportq k state nonzero).2.2⟩)
    exact ⟨gain.1, gain.2.trans positionPower⟩
  have pieceBounds (i : Fin 10) : Integrable (q i) source ∧
      |c * ∫ state, q i state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    fin_cases i
    · exact ⟨time.1, time.2.trans timePower⟩
    · exact ⟨incoming.1, incoming.2.trans velocityToCommon⟩
    · exact ⟨outgoing.1, outgoing.2.trans velocityToCommon⟩
    · exact ⟨cross.1, cross.2.trans velocityToCommon⟩
    · exact external 1 (by decide) (by decide) 4 (fun _ member => member)
    · exact external 3 (by decide) (by decide) 5 (fun _ member => member)
    · exact pair 0 1 (by decide) (by decide) 6 (fun _ member => member)
    · exact pair 0 3 (by decide) (by decide) 7 (fun _ member => member)
    · exact pair 1 2 (by decide) (by decide) 8 (fun _ member => member)
    · exact pair 2 3 (by decide) (by decide) 9 (fun _ member => member)
  have covered := integrable_cover_and_abs_scaled_integral_le source E
    (measurableSet_event p _ _ tstar center) pieces
    (event_subset_iUnion_pieceEvent p _ _ tstar center) Q hQ c
    (epsilon ^ upsilon * B * L ^ P) pieceBounds
  refine ⟨covered.1, covered.2.trans ?_⟩
  calc
    10 * (epsilon ^ upsilon * B * L ^ P) = (epsilon ^ upsilon * B * L ^ P) * 10 := by ring
    _ ≤ (epsilon ^ upsilon * B * L ^ P) * L :=
      mul_le_mul_of_nonneg_left ten_le_L
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
          (Real.rpow_nonneg positiveL.le P))
    _ = epsilon ^ upsilon * B * L ^ (P + 1) := by
      rw [Real.rpow_add positiveL, Real.rpow_one]
      ring

end

end Boltzmann.Molecule.ActualOCompositeWeakEventGain
