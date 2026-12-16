module

public import Boltzmann.Estimates.ActualCompositeWeakEventGain
public import Boltzmann.Estimates.ActualOneFixedTopTimeLogGain
public import Boltzmann.Estimates.ActualFixedTopWeakVelocityEventGain
public import Boltzmann.Estimates.ActualFixedTopWeakPositionEventGain
public import Boltzmann.Estimates.ActualFixedTopCExternalPositionEventGain

/-!
# All four original (9.14) alternatives on the actual fixed-TOP0 C source


Locked Proposition9.2(1), printed75--78. The literal event below uses the
original signed clock, distinct ORIGINAL incident velocity and position
pairs, and an arbitrary-center incident position excluding TOP0. It is
not the bottom-fixed composite event, and no source covariance is used.

Four positive restrictions of abs Q have actual source L1 by the four
existing fixed-TOP estimates before they dominate the signed union test.
The dimension/tau-only max11 threshold already contains every branch
threshold. The full maximum of the three REAL log exponents is retained,
including negative Cv; one additional log power absorbs four terms.

The original D, every phase box, fixed tuple, test and epsilon factor
remain unchanged. No selected witness, finite source, input L1, source
law, ambient-AE trace or own-norm premise is supplied. This C-only
pointwise-test source estimate is not an O result, profile theorem,
literal physical-operator identification or complete Proposition9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopCCompositeWeakEventGain

open MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem integrable_cover_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (event : Set α) (measurableEvent : MeasurableSet event)
    (pieces : Fin 4 → Set α) (covered : event ⊆ ⋃ i, pieces i)
    (Q : α → ℝ) (measurableQ : Measurable Q) (c K : ℝ)
    (bounds : ∀ i, Integrable ((pieces i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (pieces i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable (event.indicator Q) μ ∧
      |c * ∫ x, event.indicator Q x ∂μ| ≤ 4 * K := by
  classical
  let q : Fin 4 → α → ℝ := fun i => (pieces i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 4) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ pieces i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 4, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |event.indicator Q x| ≤ ∑ i : Fin 4, q i x := by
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
    _ ≤ |c| * ∫ x, ∑ i : Fin 4, q i x ∂μ :=
      mul_le_mul_of_nonneg_left
        (integral_mono integrableEvent.abs sumIntegrable domination) (abs_nonneg c)
    _ = ∑ i : Fin 4, |c * ∫ x, q i x ∂μ| := by
      rw [integral_finsetSum Finset.univ (fun i _ => (bounds i).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (integral_nonneg (nonnegative i))]
    _ ≤ ∑ _i : Fin 4, K := Finset.sum_le_sum (fun i _ => (bounds i).2)
    _ = 4 * K := by simp

/-- The full literal four-alternative C event has an actual retained-TOP
source L1 estimate and coefficient-one epsilon/log gain, at every fixed
tuple and arbitrary time/position center. The threshold depends only on
dimension and layer width, before the free exponent and test parameters. -/
theorem integrable_and_abs_normalizedIntegral_le_C_composite_event_log
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (tstar : ℝ) (center : Position d)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let E : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
        state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
        (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
        (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
    let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
        (((d : ℝ) + 1) * max 0 Cv + 3))
    Integrable (E.indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, E.indicator Q state ∂source| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^ (P + 1) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
  let c := definition73AssociatedEpsilonFactor d M epsilon
  let L := |Real.log epsilon|
  let Pt := ((d : ℝ) + 1) * Cv + 1
  let Pv := max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1
  let Px := ((d : ℝ) + 1) * max 0 Cv + 3
  let P := max Pt (max Pv Px)
  let timeEvent : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon}
  let velocityEvent := OriginalWeakVelocityEvent.event (d := d) atom (epsilon ^ upsilon)
  let externalEvent : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
      ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
  let positionEvent : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
      ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
  let E := timeEvent ∪ (velocityEvent ∪ (externalEvent ∪ positionEvent))
  change Integrable (E.indicator Q) source ∧
    |c * ∫ state, E.indicator Q state ∂source| ≤ epsilon ^ upsilon * B * L ^ (P + 1)
  let T := ActualCompositeWeakEventGain.thresholdCoefficient d tau
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let ball := (Estimates.euclideanBallVolumeConstant d).toReal
  let Kt := 4 * sigma * ball
  let Kv := ActualWeakVelocityUnionGain.thresholdCoefficient d tau
  let full := sigma * ball *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let normal := sigma *
    (4 * ball + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let perpendicular := sigma *
    (4 * ball + (2 : ℝ) ^ (2 * d - 1) *
      (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let Kx := max full (max normal perpendicular)
  have coefficient : T = max 11 (max Kv (max Kt Kx)) := rfl
  have eleven_le : (11 : ℝ) ≤ T := by
    rw [coefficient]
    exact le_max_left _ _
  have one_le : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 11).trans eleven_le
  have three_le : (3 : ℝ) ≤ T := (by norm_num : (3 : ℝ) ≤ 11).trans eleven_le
  have six_le : (6 : ℝ) ≤ T := (by norm_num : (6 : ℝ) ≤ 11).trans eleven_le
  have velocity_le : Kv ≤ T := by
    rw [coefficient]
    exact (le_max_left Kv _).trans (le_max_right 11 _)
  have time_le : Kt ≤ T := by
    rw [coefficient]
    exact ((le_max_left Kt Kx).trans (le_max_right Kv _)).trans (le_max_right 11 _)
  have position_le : Kx ≤ T := by
    rw [coefficient]
    exact ((le_max_right Kt Kx).trans (le_max_right Kv _)).trans (le_max_right 11 _)
  have full_le : full ≤ T := (le_max_left full _).trans position_le
  have normal_le : normal ≤ T :=
    (le_max_left normal perpendicular).trans ((le_max_right full _).trans position_le)
  have perpendicular_le : perpendicular ≤ T :=
    (le_max_right normal perpendicular).trans ((le_max_right full _).trans position_le)
  have reordered_le : max normal (max perpendicular full) ≤ T :=
    max_le normal_le (max_le perpendicular_le full_le)
  have smallTime : epsilon ≤ Real.exp (-(max 1 Kt)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le time_le)))
  have smallVelocity : epsilon ≤ Real.exp (-Kv) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg velocity_le))
  have smallExternal : epsilon ≤ Real.exp (-(max 3 (max normal (max perpendicular full)))) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le three_le reordered_le)))
  have smallPosition : epsilon ≤ Real.exp (-(max 6 (max normal (max perpendicular full)))) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le six_le reordered_le)))
  have logarithm : Real.log epsilon ≤ -T := (Real.log_le_iff_le_exp he).mpr hsmall
  have four_le_L : (4 : ℝ) ≤ L :=
    ((by norm_num : (4 : ℝ) ≤ 11).trans eleven_le).trans
      ((by linarith : T ≤ -Real.log epsilon).trans (neg_le_abs _))
  have one_le_L : (1 : ℝ) ≤ L := (by norm_num : (1 : ℝ) ≤ 4).trans four_le_L
  have positiveL : 0 < L := zero_lt_one.trans_le one_le_L
  have power_le (exponent : ℝ) (h : exponent ≤ P) :
      epsilon ^ upsilon * B * L ^ exponent ≤ epsilon ^ upsilon * B * L ^ P :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_L h)
      (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
  have timePower := power_le Pt (le_max_left _ _)
  have velocityPower := power_le Pv ((le_max_left Pv Px).trans (le_max_right Pt _))
  have positionPower := power_le Px ((le_max_right Pv Px).trans (le_max_right Pt _))
  have measurableTime : MeasurableSet timeEvent :=
    measurableSet_le (by fun_prop) measurable_const
  have measurableVelocity : MeasurableSet velocityEvent :=
    OriginalWeakVelocityEvent.measurableSet_event atom _
  have measurableExternal : MeasurableSet externalEvent := by
    simp only [externalEvent, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_le
          (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
            ‖(state.1 edge).1 - center‖) from by fun_prop)
          measurable_const))
  have measurablePosition : MeasurableSet positionEvent := by
    simp only [positionEvent, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).1 - (state.1 edge').1‖) from by fun_prop)
            measurable_const)))
  have measurableE : MeasurableSet E :=
    measurableTime.union (measurableVelocity.union (measurableExternal.union measurablePosition))
  let pieces : Fin 4 → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    ![timeEvent, velocityEvent, externalEvent, positionEvent]
  let q : Fin 4 → Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun i => (pieces i).indicator (fun state => |Q state|)
  have absBound (state) : |(|Q state|)| ≤ B := by
    simpa only [abs_abs] using bound state
  have absSupport (state) (nonzero : |Q state| ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ L ^ Cv) := by
    apply support state
    intro zero
    exact nonzero (by rw [zero, abs_zero])
  have measurableq0 : Measurable (q 0) := hQ.abs.indicator measurableTime
  have boundq0 (state) : |q 0 state| ≤ B := by
    by_cases member : state ∈ timeEvent
    · simpa only [q, pieces, Matrix.cons_val_zero, Set.indicator_of_mem member, abs_abs] using
        bound state
    · simpa only [q, pieces, Matrix.cons_val_zero, Set.indicator_of_notMem member, abs_zero] using hB
  have supportq0 (state) (nonzero : q 0 state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ L ^ Cv) ∧
      |state.2 atom - tstar| ≤ epsilon ^ upsilon := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have original : |Q state| ≠ 0 := by
      simpa only [q, pieces, Matrix.cons_val_zero, Set.indicator_of_mem member] using nonzero
    exact ⟨(absSupport state original).1, (absSupport state original).2, member⟩
  have time := ActualOneFixedTopTimeLogGain.integrable_and_abs_normalizedIntegral_le_time_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape
    layers tau he smallTime upsilon hupsilon fixed tstar Cx Cv centers
    (q 0) measurableq0 B hB boundq0 supportq0
  have velocity :=
    ActualFixedTopWeakVelocityEventGain.integrable_and_abs_normalizedIntegral_le_C_weak_velocity_event_log
      hd schedule hpath presentations one top_shape fixed_shape hC
      layers tau he smallVelocity upsilon hupsilon fixed Cx Cv centers
      (fun state => |Q state|) hQ.abs B hB absBound absSupport
  have external :=
    ActualFixedTopCExternalPositionEventGain.integrable_and_abs_normalizedIntegral_le_C_external_position_event_log
      hd schedule hpath presentations one top_shape fixed_shape hC
      layers tau he smallExternal upsilon hupsilon fixed Cx Cv centers center
      (fun state => |Q state|) hQ.abs B hB absBound absSupport
  have position :=
    ActualFixedTopWeakPositionEventGain.integrable_and_abs_normalizedIntegral_le_C_weak_position_event_log
      hd schedule hpath presentations one top_shape fixed_shape hC
      layers tau he smallPosition upsilon hupsilon fixed Cx Cv centers
      (fun state => |Q state|) hQ.abs B hB absBound absSupport
  have pieceBounds (i : Fin 4) : Integrable (q i) source ∧
      |c * ∫ state, q i state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    fin_cases i
    · exact ⟨time.1, time.2.trans timePower⟩
    · exact ⟨velocity.1, velocity.2.trans velocityPower⟩
    · exact ⟨external.1, external.2.trans positionPower⟩
    · exact ⟨position.1, position.2.trans positionPower⟩
  have covered : E ⊆ ⋃ i : Fin 4, pieces i := by
    intro state member
    apply Set.mem_iUnion.mpr
    rcases member with near | near | near | near
    · exact ⟨0, near⟩
    · exact ⟨1, near⟩
    · exact ⟨2, near⟩
    · exact ⟨3, near⟩
  have unionBound := integrable_cover_and_abs_scaled_integral_le source E measurableE
    pieces covered Q hQ c (epsilon ^ upsilon * B * L ^ P) pieceBounds
  refine ⟨unionBound.1, unionBound.2.trans ?_⟩
  calc
    4 * (epsilon ^ upsilon * B * L ^ P) = (epsilon ^ upsilon * B * L ^ P) * 4 := by ring
    _ ≤ (epsilon ^ upsilon * B * L ^ P) * L :=
      mul_le_mul_of_nonneg_left four_le_L
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
          (Real.rpow_nonneg positiveL.le P))
    _ = epsilon ^ upsilon * B * L ^ (P + 1) := by
      rw [Real.rpow_add positiveL P 1, Real.rpow_one]
      ring

end

end Boltzmann.Molecule.ActualFixedTopCCompositeWeakEventGain
