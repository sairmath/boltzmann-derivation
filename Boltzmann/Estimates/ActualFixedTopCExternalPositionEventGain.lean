module

public import Boltzmann.Estimates.ActualOneFixedTopCFirstBottomExternalPositionLogGain
public import Boltzmann.Estimates.ActualOneFixedTopCSecondBottomExternalPositionLogGain
public import Boltzmann.Estimates.ActualOneFixedTopExternalPositionLogGain
public import Boltzmann.Molecule.OriginalWeakVelocityEvent

/-!
# The literal C external-position event at every actual fixed TOP0


Locked Proposition9.2(1)/(9.14), third alternative, printed75--78.
An ORIGINAL incident edge other than fixed TOP0 may lie within
epsilon^(1-upsilon) of an arbitrary external center. The edge witnessing
this event may vary with the state. Genuine presentation coverage
reduces it to BOTTOM0, BOTTOM1 or TOP1, without slot distinctness assumptions.

The native normal, perpendicular and full-tube bounds control three
positive restrictions of abs Q. They first supply every-fixed source L1;
their sum then dominates the SAME event-selected signed Q. No globally
chosen edge, source finiteness, ambient-AE trace or source law is assumed.
One extra logarithm absorbs three terms, with exact dimension/tau-only
threshold max(3, max(Knormal,max(Kperp,Kfull))) and arbitrary real Cv.

The literal original D, all phase boxes, fixed TOP0, signed clocks and
epsilon normalization remain. The center is unrestricted, including
coincidence with a supplied fixed position. This is the C external-position
alternative only, not O, an own-norm/profile or physical-operation theorem,
the full composite event or complete Proposition9.2/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopCExternalPositionEventGain

open MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem integrable_event_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (measurableE : MeasurableSet E) (sets : Fin 3 → Set α)
    (covered : E ⊆ ⋃ i, sets i)
    (Q : α → ℝ) (measurableQ : Measurable Q) (c K : ℝ)
    (bounds : ∀ i, Integrable ((sets i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (sets i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable (E.indicator Q) μ ∧
      |c * ∫ x, E.indicator Q x ∂μ| ≤ 3 * K := by
  classical
  let q : Fin 3 → α → ℝ := fun i => (sets i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 3) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ sets i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 3, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |E.indicator Q x| ≤ ∑ i : Fin 3, q i x := by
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
    _ ≤ |c| * ∫ x, ∑ i : Fin 3, q i x ∂μ :=
      mul_le_mul_of_nonneg_left
        (integral_mono unionIntegrable.abs sumIntegrable domination) (abs_nonneg c)
    _ = ∑ i : Fin 3, |c * ∫ x, q i x ∂μ| := by
      rw [integral_finsetSum Finset.univ (fun i _ => (bounds i).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (integral_nonneg (nonnegative i))]
    _ ≤ ∑ _i : Fin 3, K := Finset.sum_le_sum (fun i _ => (bounds i).2)
    _ = 3 * K := by simp

/-- The literal original nonfixed-edge external-position event has an actual
retained-fixed-TOP source L1 estimate and coefficient-one logarithmic gain.
The threshold depends only on d and fixed tau, before the free exponent,
fixed tuple, real support exponents, centers, test and numerical bound vary. -/
theorem integrable_and_abs_normalizedIntegral_le_C_external_position_event_log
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
    (hsmall : epsilon ≤ Real.exp (-(max 3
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
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv)) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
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
    {state | ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
      edge ≠ p.topEdgeAtSlot 0 ∧ ‖(state.1 edge).1 - center‖ ≤ r}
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
  let T := max 3 (max Knormal (max Kperp Kfull))
  change epsilon ≤ Real.exp (-T) at hsmall
  have three_le : (3 : ℝ) ≤ T := le_max_left _ _
  have one_le : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 3).trans three_le
  have normal_le : Knormal ≤ T :=
    (le_max_left Knormal (max Kperp Kfull)).trans (le_max_right 3 _)
  have perp_le : Kperp ≤ T :=
    (le_max_left Kperp Kfull).trans
      ((le_max_right Knormal (max Kperp Kfull)).trans (le_max_right 3 _))
  have full_le : Kfull ≤ T :=
    (le_max_right Kperp Kfull).trans
      ((le_max_right Knormal (max Kperp Kfull)).trans (le_max_right 3 _))
  have smallNormal : epsilon ≤ Real.exp (-(max 1 Knormal)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le normal_le)))
  have smallPerp : epsilon ≤ Real.exp (-(max 1 Kperp)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le perp_le)))
  have smallFull : epsilon ≤ Real.exp (-(max 1 Kfull)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le full_le)))
  have logarithm : Real.log epsilon ≤ -T := (Real.log_le_iff_le_exp he).mpr hsmall
  have three_le_L : (3 : ℝ) ≤ L := three_le.trans
    ((by linarith : T ≤ -Real.log epsilon).trans (neg_le_abs _))
  have positiveL : 0 < L := (by norm_num : (0 : ℝ) < 3).trans_le three_le_L
  let pairSets : Fin 3 → Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    ![{state | ‖(state.1 (p.bottomEdgeAtSlot 0)).1 - center‖ ≤ r},
      {state | ‖(state.1 (p.bottomEdgeAtSlot 1)).1 - center‖ ≤ r},
      {state | ‖(state.1 (p.topEdgeAtSlot 1)).1 - center‖ ≤ r}]
  have measurablePairs (i : Fin 3) : MeasurableSet (pairSets i) := by
    fin_cases i <;> dsimp [pairSets] <;>
      exact measurableSet_le (by fun_prop) measurable_const
  let q : Fin 3 → Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    fun i => (pairSets i).indicator (fun state => |Q state|)
  have measurableq (i : Fin 3) : Measurable (q i) :=
    hQ.abs.indicator (measurablePairs i)
  have boundq (i : Fin 3) (state) : |q i state| ≤ B := by
    by_cases member : state ∈ pairSets i
    · simpa only [q, Set.indicator_of_mem member, abs_abs] using bound state
    · simpa only [q, Set.indicator_of_notMem member, abs_zero] using hB
  have supportq (i : Fin 3) (state) (nonzero : q i state ≠ 0) :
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
  have firstBottom :=
    ActualOneFixedTopCFirstBottomExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_C_first_bottom_external_position_log
      (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape hC
      layers tau he smallNormal upsilon hupsilon fixed Cx Cv centers center
      (q 0) (measurableq 0) B hB (boundq 0) (supportq 0)
  have secondBottom :=
    ActualOneFixedTopCSecondBottomExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_C_second_bottom_external_position_log
      hd schedule hpath presentations one top_shape fixed_shape hC
      layers tau he smallPerp upsilon hupsilon fixed Cx Cv centers center
      (q 1) (measurableq 1) B hB (boundq 1) (supportq 1)
  have otherTop :=
    ActualOneFixedTopExternalPositionLogGain.integrable_and_abs_normalizedIntegral_le_top_position_log
      (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape
      layers tau he smallFull upsilon hupsilon fixed Cx Cv centers center
      (q 2) (measurableq 2) B hB (boundq 2) (supportq 2)
  have pairBounds (i : Fin 3) : Integrable (q i) source ∧
      |c * ∫ state, q i state ∂source| ≤ epsilon ^ upsilon * B * L ^ P := by
    fin_cases i
    · exact firstBottom
    · exact secondBottom
    · exact otherTop
  have measurableE : MeasurableSet E := by
    simp only [E, Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_le
          (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
            ‖(state.1 edge).1 - center‖) from by fun_prop)
          measurable_const))
  have covered : E ⊆ ⋃ i : Fin 3, pairSets i := by
    intro state member
    obtain ⟨edge, incident, different, close⟩ := member
    apply Set.mem_iUnion.mpr
    rcases OriginalWeakVelocityEvent.incident_eq_one_of_four p edge incident with
        rfl | rfl | rfl | rfl
    · exact ⟨0, close⟩
    · exact ⟨1, close⟩
    · exact False.elim (different rfl)
    · exact ⟨2, close⟩
  have unionBound := integrable_event_and_abs_scaled_integral_le source E measurableE
    pairSets covered Q hQ c (epsilon ^ upsilon * B * L ^ P) pairBounds
  refine ⟨unionBound.1, unionBound.2.trans ?_⟩
  calc
    3 * (epsilon ^ upsilon * B * L ^ P) = (epsilon ^ upsilon * B * L ^ P) * 3 := by ring
    _ ≤ (epsilon ^ upsilon * B * L ^ P) * L :=
      mul_le_mul_of_nonneg_left three_le_L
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

end Boltzmann.Molecule.ActualFixedTopCExternalPositionEventGain
