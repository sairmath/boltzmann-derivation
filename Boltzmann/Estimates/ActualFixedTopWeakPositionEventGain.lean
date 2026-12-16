module

public import Boltzmann.Estimates.ActualOneFixedTopSerialPositionPairLogGain
public import Boltzmann.Estimates.ActualOneFixedTopCrossPositionPairLogGain
public import Boltzmann.Estimates.ActualOneFixedTopBottomPositionPairLogGain
public import Boltzmann.Estimates.ActualOneFixedTopSecondSerialPositionPairLogGain
public import Boltzmann.Estimates.ActualOneFixedTopSecondCrossPositionPairLogGain
public import Boltzmann.Estimates.ActualOneFixedTopTopPositionPairLogGain
public import Boltzmann.Molecule.OriginalWeakVelocityEvent

/-!
# The original weak-position event on every actual fixed-top C source


Locked Proposition 9.2(1), the fourth alternative in (9.14), and its proof,
complete printed pages 75--78. The near pair is an existential over
DISTINCT ORIGINAL incident edges and can vary with the state. Genuine
presentations give a measurable six-pair cover without assuming that
all four slots represent distinct edges or selecting a global witness.

Six positive pair restrictions of abs Q dominate the SAME original-event
restriction of signed Q. The actual top-source pair estimates first derive
L1. Their common real logarithmic exponent is retained, including for
negative Cv. The maximum of the normal, perpendicular and full-tube
thresholds, together with L >= 6, absorbs the finite sum with one extra
logarithmic power. All original D, phase boxes, fixed tuples and source
normalization remain unchanged.

A pointwise phase-coordinate swap reuses the existing combinatorial
incident-edge coverage and Borel event theorem. It does not transport any
source measure, replace Q or assert a covariance law. No source-L1,
finite-source, fixed-speed, readback or ambient-AE premise is supplied.
This is the C-only position alternative, not the O case, the full
composite event, an own-norm/profile law or the whole Proposition 9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopWeakPositionEventGain

open MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem integrable_event_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (measurableE : MeasurableSet E) (sets : Fin 6 → Set α)
    (covered : E ⊆ ⋃ i, sets i)
    (Q : α → ℝ) (measurableQ : Measurable Q) (c K : ℝ)
    (bounds : ∀ i, Integrable ((sets i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (sets i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable (E.indicator Q) μ ∧
      |c * ∫ x, E.indicator Q x ∂μ| ≤ 6 * K := by
  classical
  let q : Fin 6 → α → ℝ := fun i => (sets i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 6) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ sets i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 6, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |E.indicator Q x| ≤ ∑ i : Fin 6, q i x := by
    by_cases member : x ∈ E
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (covered member)
      calc
        _ = q i x := by simp only [q, Set.indicator_of_mem member, Set.indicator_of_mem hi]
        _ ≤ _ := Finset.single_le_sum (fun j _ => nonnegative j x) (Finset.mem_univ i)
    · simpa only [Set.indicator_of_notMem member, abs_zero] using
        Finset.sum_nonneg (fun i _ => nonnegative i x)
  have unionIntegrable : Integrable (E.indicator Q) μ :=
    sumIntegrable.mono'
      (measurableQ.indicator measurableE).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using domination x))
  refine ⟨unionIntegrable, ?_⟩
  calc
    _ = |c| * |∫ x, E.indicator Q x ∂μ| := abs_mul _ _
    _ ≤ |c| * ∫ x, |E.indicator Q x| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg c)
    _ ≤ |c| * ∫ x, ∑ i : Fin 6, q i x ∂μ :=
      mul_le_mul_of_nonneg_left
        (integral_mono unionIntegrable.abs sumIntegrable domination) (abs_nonneg c)
    _ = ∑ i : Fin 6, |c * ∫ x, q i x ∂μ| := by
      rw [integral_finsetSum Finset.univ (fun i _ => (bounds i).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (integral_nonneg (nonnegative i))]
    _ ≤ ∑ _i : Fin 6, K := Finset.sum_le_sum (fun i _ => (bounds i).2)
    _ = 6 * K := by simp

/-- The literal original distinct-edge position event has an actual
retained-fixed-TOP source L1 estimate and coefficient-one logarithmic gain.
The threshold depends only on d and fixed tau, before the free exponent,
fixed tuple, real support exponents, centers, test and numerical bound vary. -/
theorem integrable_and_abs_normalizedIntegral_le_C_weak_position_event_log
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
    (hsmall : epsilon ≤ Real.exp (-(max 6
      (max
        ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
            (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ))))
        (max
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
              (2 : ℝ) ^ (2 * d - 1) *
                (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ))))
          ((HardSphere.collisionSphereMeasure d Set.univ).toReal *
            (Estimates.euclideanBallVolumeConstant d).toReal *
            (4 + (2 : ℝ) ^ d *
              (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))))))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
    let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
    Integrable (event.indicator Q) source ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, event.indicator Q state ∂source| ≤
        epsilon ^ upsilon * B *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let p := presentations atom
  let source := retainedFixedTopKernel schedule hpath presentations epsilon fixed
  let c := definition73AssociatedEpsilonFactor d M epsilon
  let L := |Real.log epsilon|
  let P := ((d : ℝ) + 1) * max 0 Cv + 2
  let r := epsilon ^ (1 - upsilon)
  let E : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge' ∈ M.edgesAtAtom atom ∧ edge ≠ edge' ∧
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ r}
  change Integrable (E.indicator Q) source ∧
    |c * ∫ state, E.indicator Q state ∂source| ≤
      epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * max 0 Cv + 3)
  let Knormal := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
      (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let Kperp := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (4 * (Estimates.euclideanBallVolumeConstant d).toReal +
      (2 : ℝ) ^ (2 * d - 1) * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let Kfull := (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let T := max 6 (max Knormal (max Kperp Kfull))
  change epsilon ≤ Real.exp (-T) at hsmall
  have six_le : (6 : ℝ) ≤ T := le_max_left _ _
  have one_le : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 6).trans six_le
  have normal_le : Knormal ≤ T :=
    (le_max_left Knormal (max Kperp Kfull)).trans (le_max_right 6 _)
  have perp_le : Kperp ≤ T :=
    (le_max_left Kperp Kfull).trans
      ((le_max_right Knormal (max Kperp Kfull)).trans (le_max_right 6 _))
  have full_le : Kfull ≤ T :=
    (le_max_right Kperp Kfull).trans
      ((le_max_right Knormal (max Kperp Kfull)).trans (le_max_right 6 _))
  have smallNormal : epsilon ≤ Real.exp (-(max 1 Knormal)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le normal_le)))
  have smallPerp : epsilon ≤ Real.exp (-(max 1 Kperp)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le perp_le)))
  have smallFull : epsilon ≤ Real.exp (-(max 1 Kfull)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le full_le)))
  have logarithm : Real.log epsilon ≤ -T := (Real.log_le_iff_le_exp he).mpr hsmall
  have six_le_L : (6 : ℝ) ≤ L := six_le.trans
    ((by linarith : T ≤ -Real.log epsilon).trans (neg_le_abs _))
  have positiveL : 0 < L := (by norm_num : (0 : ℝ) < 6).trans_le six_le_L
  let pairSets : Fin 6 → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    ![{state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
          (state.1 (p.bottomEdgeAtSlot 1)).1‖ ≤ r},
      {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
          (state.1 (p.topEdgeAtSlot 0)).1‖ ≤ r},
      {state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 -
          (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ r},
      {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 -
          (state.1 (p.topEdgeAtSlot 0)).1‖ ≤ r},
      {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 -
          (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ r},
      {state | ‖(state.1 (p.topEdgeAtSlot 0)).1 -
          (state.1 (p.topEdgeAtSlot 1)).1‖ ≤ r}]
  have measurablePairs (i : Fin 6) : MeasurableSet (pairSets i) := by
    fin_cases i <;> dsimp [pairSets] <;>
      exact measurableSet_le (by fun_prop) measurable_const
  let q : Fin 6 → Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun i => (pairSets i).indicator (fun state => |Q state|)
  have measurableq (i : Fin 6) : Measurable (q i) :=
    hQ.abs.indicator (measurablePairs i)
  have boundq (i : Fin 6) (state) : |q i state| ≤ B := by
    by_cases member : state ∈ pairSets i
    · simpa only [q, Set.indicator_of_mem member, abs_abs] using bound state
    · simpa only [q, Set.indicator_of_notMem member, abs_zero] using hB
  have supportq (i : Fin 6) (state) (nonzero : q i state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cx ∧ ‖(state.1 edge).2‖ ≤ L ^ Cv) ∧
      state ∈ pairSets i := by
    have member : state ∈ pairSets i := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have original : Q state ≠ 0 := by
      intro zero
      apply nonzero
      simp only [q, Set.indicator_of_mem member, zero, abs_zero]
    exact ⟨(support state original).1, (support state original).2, member⟩
  have bottomPair := ActualOneFixedTopBottomPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_bottom_position_pair_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape
    layers tau he smallFull upsilon hupsilon fixed Cx Cv centers
    (q 0) (measurableq 0) B hB (boundq 0) (supportq 0)
  have firstSerial := ActualOneFixedTopSerialPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_C_serial_position_pair_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallNormal upsilon hupsilon fixed Cx Cv centers
    (q 1) (measurableq 1) B hB (boundq 1) (fun state nonzero =>
      ⟨(supportq 1 state nonzero).1, (supportq 1 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 1 state nonzero).2.2⟩)
  have secondCross := ActualOneFixedTopSecondCrossPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_C_second_cross_position_pair_log
    hd schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallPerp upsilon hupsilon fixed Cx Cv centers
    (q 2) (measurableq 2) B hB (boundq 2) (fun state nonzero =>
      ⟨(supportq 2 state nonzero).1, (supportq 2 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 2 state nonzero).2.2⟩)
  have firstCross := ActualOneFixedTopCrossPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_C_cross_position_pair_log
    hd schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallPerp upsilon hupsilon fixed Cx Cv centers
    (q 3) (measurableq 3) B hB (boundq 3) (fun state nonzero =>
      ⟨(supportq 3 state nonzero).1, (supportq 3 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 3 state nonzero).2.2⟩)
  have secondSerial := ActualOneFixedTopSecondSerialPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_C_second_serial_position_pair_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape hC
    layers tau he smallNormal upsilon hupsilon fixed Cx Cv centers
    (q 4) (measurableq 4) B hB (boundq 4) (fun state nonzero =>
      ⟨(supportq 4 state nonzero).1, (supportq 4 state nonzero).2.1,
        (norm_sub_rev _ _).le.trans (supportq 4 state nonzero).2.2⟩)
  have topPair := ActualOneFixedTopTopPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_top_position_pair_log
    (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape
    layers tau he smallFull upsilon hupsilon fixed Cx Cv centers
    (q 5) (measurableq 5) B hB (boundq 5) (supportq 5)
  have pairBounds (i : Fin 6) : Integrable (q i) source ∧
      |c * ∫ state, q i state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    fin_cases i
    · exact bottomPair
    · exact firstSerial
    · exact secondCross
    · exact firstCross
    · exact secondSerial
    · exact topPair
  let swapPhase : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d M :=
    fun state => ((fun edge => ((state.1 edge).2, (state.1 edge).1)), state.2)
  have measurableSwap : Measurable swapPhase := by
    dsimp only [swapPhase]
    fun_prop
  have measurableE : MeasurableSet E := by
    change MeasurableSet
      (swapPhase ⁻¹' OriginalWeakVelocityEvent.event (d := d) atom r)
    exact (OriginalWeakVelocityEvent.measurableSet_event atom r).preimage measurableSwap
  have covered : E ⊆ ⋃ i : Fin 6, pairSets i := by
    intro state member
    have swappedMember :
        swapPhase state ∈ OriginalWeakVelocityEvent.event (d := d) atom r := member
    apply Set.mem_iUnion.mpr
    rcases OriginalWeakVelocityEvent.mem_event_implies_six_pairs p r
        (swapPhase state) swappedMember with close | close | close | close | close | close
    · exact ⟨0, close⟩
    · exact ⟨1, close⟩
    · exact ⟨2, close⟩
    · exact ⟨3, close⟩
    · exact ⟨4, close⟩
    · exact ⟨5, close⟩
  have unionBound := integrable_event_and_abs_scaled_integral_le source E measurableE
    pairSets covered Q hQ c (epsilon ^ upsilon * B * L ^ P) pairBounds
  refine ⟨unionBound.1, unionBound.2.trans ?_⟩
  calc
    6 * (epsilon ^ upsilon * B * L ^ P) = (epsilon ^ upsilon * B * L ^ P) * 6 := by ring
    _ ≤ (epsilon ^ upsilon * B * L ^ P) * L :=
      mul_le_mul_of_nonneg_left six_le_L
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
          (Real.rpow_nonneg positiveL.le P))
    _ = epsilon ^ upsilon * B * L ^ (P + 1) := by
      rw [Real.rpow_add positiveL P 1, Real.rpow_one]
      ring
    _ = epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * max 0 Cv + 3) := by
      have exponent : P + 1 = ((d : ℝ) + 1) * max 0 Cv + 3 := by
        dsimp only [P]
        ring
      rw [exponent]

end

end Boltzmann.Molecule.ActualFixedTopWeakPositionEventGain
