module

public import Boltzmann.Estimates.ActualFullIndexedVelocityLogGain
public import Boltzmann.Estimates.ActualFullIndexedPositionPairLogGain
public import Boltzmann.Estimates.ActualFullExternalPositionLogGain

/-!
# The literal three-way (9.16) alternative on the actual full source


Locked Proposition9.2(2), complete printed75--78. The supplied legal
original indices i,j and external center remain fixed parameters. The
position-pair, external-position and velocity-pair alternatives may vary
with the original input; no single branch is assumed on the whole support.
The original full-associated test, strict D, all-edge phase boxes, actual
regular source and its epsilon normalization are unchanged.

Each of three positive restrictions of abs Q has genuine source L1 by
an existing indexed full-source estimate. Their sum dominates abs Q on
the stated support, giving original-Q L1 before the signed integral bound.
The dimension/tau-only threshold ensures |log epsilon| >= 3 and dominates
all branch thresholds. A maximum of the COMPLETE real exponents, followed
by one extra log power, absorbs the three terms even for negative Cx/Cv.

No source identity, finite source mass, input L1, disjointness, new angular
law, ambient essential-norm trace or fixed-end premise is supplied. This
is the regular full-source three-way pointwise-test estimate, not an
unrestricted Delta identification or complete Proposition9.2/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullCompositeWeakEventGain

open MeasureTheory

noncomputable section

private theorem integrable_cover_and_abs_scaled_integral_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (pieces : Fin 3 → Set α) (Q : α → ℝ) (measurableQ : Measurable Q)
    (covered : ∀ x, Q x ≠ 0 → ∃ i, x ∈ pieces i) (c K : ℝ)
    (bounds : ∀ i, Integrable ((pieces i).indicator (fun x => |Q x|)) μ ∧
      |c * ∫ x, (pieces i).indicator (fun y => |Q y|) x ∂μ| ≤ K) :
    Integrable Q μ ∧ |c * ∫ x, Q x ∂μ| ≤ 3 * K := by
  classical
  let q : Fin 3 → α → ℝ := fun i => (pieces i).indicator (fun x => |Q x|)
  have nonnegative (i : Fin 3) (x : α) : 0 ≤ q i x := by
    by_cases member : x ∈ pieces i
    · simpa only [q, Set.indicator_of_mem member] using abs_nonneg (Q x)
    · simpa only [q, Set.indicator_of_notMem member] using (le_refl (0 : ℝ))
  have sumIntegrable : Integrable (fun x => ∑ i : Fin 3, q i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (bounds i).1)
  have domination (x : α) : |Q x| ≤ ∑ i : Fin 3, q i x := by
    by_cases nonzero : Q x ≠ 0
    · obtain ⟨i, member⟩ := covered x nonzero
      calc
        _ = q i x := by simp only [q, Set.indicator_of_mem member]
        _ ≤ _ := Finset.single_le_sum (fun j _ => nonnegative j x) (Finset.mem_univ i)
    · have zero : Q x = 0 := not_ne_iff.mp nonzero
      simpa only [zero, abs_zero] using Finset.sum_nonneg (fun i _ => nonnegative i x)
  have integrableQ : Integrable Q μ :=
    sumIntegrable.mono' measurableQ.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using domination x))
  refine ⟨integrableQ, ?_⟩
  calc
    _ = |c| * |∫ x, Q x ∂μ| := abs_mul _ _
    _ ≤ |c| * ∫ x, |Q x| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg c)
    _ ≤ |c| * ∫ x, ∑ i : Fin 3, q i x ∂μ :=
      mul_le_mul_of_nonneg_left
        (integral_mono integrableQ.abs sumIntegrable domination) (abs_nonneg c)
    _ = ∑ i : Fin 3, |c * ∫ x, q i x ∂μ| := by
      rw [integral_finsetSum Finset.univ (fun i _ => (bounds i).1), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (integral_nonneg (nonnegative i))]
    _ ≤ ∑ _i : Fin 3, K := Finset.sum_le_sum (fun i _ => (bounds i).2)
    _ = 3 * K := by simp

/-- The three alternatives of (9.16), with the SAME supplied legal pair,
give original-source L1 and a coefficient-one logarithmic estimate. The
threshold depends only on d and tau, before the free exponent and tests. -/
theorem integrable_and_abs_associatedIntegral_le_composite_weak_event_log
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
        ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
      let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant
        d (tau.1 : ℝ)
      let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
      epsilon ≤ Real.exp (-(max 3 (max Kv (max Kp Ke)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support :
      let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
      let edge : Fin 4 → M.Edge :=
        Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
      ∀ input, Q input ≠ 0 →
        input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
        (∀ original : M.Edge,
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
            centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
            |Real.log epsilon| ^ Cv) ∧
        (‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
            (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
            epsilon ^ (1 - upsilon) ∨
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
            epsilon ^ (1 - upsilon) ∨
          ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).2 -
            (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).2‖ ≤
            epsilon ^ upsilon)) :
    let Pv := max ((d : ℝ) * (Cx + Cv))
      (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
    let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
    let Pe := (2 * (d : ℝ) + 1) * Cv + 1
    let P := max Pv (max Pp Pe)
    Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^ (P + 1) := by
  classical
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let source : Measure (Definition73RealAssociatedVariables d M) :=
    schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d M epsilon
  let L := |Real.log epsilon|
  let A := (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B)
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let Kv := max ((tau.1 : ℝ) * sigma * c ^ 3)
    ((2 : ℝ) ^ (d + 1) * (tau.1 : ℝ) * sigma * c ^ 2)
  let Kp := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ)
  let Ke := 2 * (tau.1 : ℝ) * sigma * c ^ 3
  let T := max 3 (max Kv (max Kp Ke))
  let Pv := max ((d : ℝ) * (Cx + Cv))
    (max ((d : ℝ) * (Cx + 2 * Cv)) ((d : ℝ) * Cx + ((d : ℝ) + 2) * Cv)) + 1
  let Pp := (d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2
  let Pe := (2 * (d : ℝ) + 1) * Cv + 1
  let P := max Pv (max Pp Pe)
  change Integrable Q source ∧ |factor * ∫ input, Q input ∂source| ≤ A * L ^ (P + 1)
  have three_le : (3 : ℝ) ≤ T := le_max_left _ _
  have one_le : (1 : ℝ) ≤ T := (by norm_num : (1 : ℝ) ≤ 3).trans three_le
  have small_of_le (K : ℝ) (hK : K ≤ T) :
      epsilon ≤ Real.exp (-(max 1 K)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le one_le hK)))
  have smallVelocity : epsilon ≤ Real.exp (-(max 1 Kv)) :=
    small_of_le _ ((le_max_left _ _).trans (le_max_right _ _))
  have smallPosition : epsilon ≤ Real.exp (-(max 1 Kp)) :=
    small_of_le _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have smallExternal : epsilon ≤ Real.exp (-(max 1 Ke)) :=
    small_of_le _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have logarithm : Real.log epsilon ≤ -T := (Real.log_le_iff_le_exp he).mpr hsmall
  have three_le_L : (3 : ℝ) ≤ L := three_le.trans
    ((by linarith : T ≤ -Real.log epsilon).trans (neg_le_abs _))
  have one_le_L : (1 : ℝ) ≤ L := (by norm_num : (1 : ℝ) ≤ 3).trans three_le_L
  have positiveL : 0 < L := zero_lt_one.trans_le one_le_L
  have nonnegativeA : 0 ≤ A :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg he.le _))
      (mul_nonneg (Real.rpow_nonneg he.le upsilon) hB)
  have power_le (exponent : ℝ) (h : exponent ≤ P) : A * L ^ exponent ≤ A * L ^ P :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_L h) nonnegativeA
  let velocityEvent : Set (Definition73RealAssociatedVariables d M) :=
    {input | ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).2 -
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).2‖ ≤ epsilon ^ upsilon}
  let positionEvent : Set (Definition73RealAssociatedVariables d M) :=
    {input | ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
      epsilon ^ (1 - upsilon)}
  let externalEvent : Set (Definition73RealAssociatedVariables d M) :=
    {input | ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
      epsilon ^ (1 - upsilon)}
  have measurableVelocity : MeasurableSet velocityEvent :=
    measurableSet_le (by fun_prop) measurable_const
  have measurablePosition : MeasurableSet positionEvent :=
    measurableSet_le (by fun_prop) measurable_const
  have measurableExternal : MeasurableSet externalEvent :=
    measurableSet_le (by fun_prop) measurable_const
  let q (S : Set (Definition73RealAssociatedVariables d M)) :=
    S.indicator (fun input => |Q input|)
  have cutBound (S : Set (Definition73RealAssociatedVariables d M)) (input) :
      |q S input| ≤ B := by
    by_cases member : input ∈ S
    · simpa only [q, Set.indicator_of_mem member, abs_abs] using bound input
    · simpa only [q, Set.indicator_of_notMem member, abs_zero] using hB
  have cutSupport (S : Set (Definition73RealAssociatedVariables d M)) (input)
      (nonzero : q S input ≠ 0) :
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ original : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
          centers original‖ ≤ L ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤ L ^ Cv) ∧
      input ∈ S := by
    have member : input ∈ S := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have original : Q input ≠ 0 := by
      intro zero
      apply nonzero
      simp only [q, Set.indicator_of_mem member, zero, abs_zero]
    exact ⟨(support input original).1, (support input original).2.1, member⟩
  have velocity :=
    ActualFullIndexedVelocityLogGain.integrable_and_abs_associatedIntegral_le_indexed_velocity_pair_log
      hd2 schedule hpath hfull presentations one bottom_shape i j hij hlegal layers tau
      he smallVelocity upsilon hupsilon Cx Cv centers
      (q velocityEvent) (hQ.abs.indicator measurableVelocity) B hB
      (cutBound velocityEvent) (cutSupport velocityEvent)
  have position :=
    ActualFullIndexedPositionPairLogGain.integrable_and_abs_associatedIntegral_le_indexed_position_pair_log
      hd2 schedule hpath hfull presentations one bottom_shape i j hij hlegal layers tau
      he smallPosition upsilon hupsilon Cx Cv centers
      (q positionEvent) (hQ.abs.indicator measurablePosition) B hB
      (cutBound positionEvent) (cutSupport positionEvent)
  have external :=
    ActualFullExternalPositionLogGain.integrable_and_abs_associatedIntegral_le_external_position_log
      (by omega : 0 < d) schedule hpath hfull presentations one bottom_shape i layers tau
      he smallExternal upsilon hupsilon Cx Cv centers xStar
      (q externalEvent) (hQ.abs.indicator measurableExternal) B hB
      (cutBound externalEvent) (cutSupport externalEvent)
  let pieces : Fin 3 → Set (Definition73RealAssociatedVariables d M) :=
    ![velocityEvent, positionEvent, externalEvent]
  have pieceBounds (k : Fin 3) : Integrable (q (pieces k)) source ∧
      |factor * ∫ input, q (pieces k) input ∂source| ≤ A * L ^ P := by
    fin_cases k
    · exact ⟨velocity.1, velocity.2.trans (power_le Pv (le_max_left _ _))⟩
    · exact ⟨position.1, position.2.trans
        (power_le Pp ((le_max_left _ _).trans (le_max_right _ _)))⟩
    · exact ⟨external.1, external.2.trans
        (power_le Pe ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have covered (input) (nonzero : Q input ≠ 0) : ∃ k : Fin 3, input ∈ pieces k := by
    rcases (support input nonzero).2.2 with near | near | near
    · exact ⟨1, near⟩
    · exact ⟨2, near⟩
    · exact ⟨0, near⟩
  have unionBound := integrable_cover_and_abs_scaled_integral_le source pieces Q hQ
    covered factor (A * L ^ P) pieceBounds
  refine ⟨unionBound.1, unionBound.2.trans ?_⟩
  calc
    3 * (A * L ^ P) = (A * L ^ P) * 3 := by ring
    _ ≤ (A * L ^ P) * L :=
      mul_le_mul_of_nonneg_left three_le_L
        (mul_nonneg nonnegativeA (Real.rpow_nonneg positiveL.le P))
    _ = A * L ^ (P + 1) := by
      rw [Real.rpow_add positiveL P 1, Real.rpow_one]
      ring

end

end Boltzmann.Molecule.ActualFullCompositeWeakEventGain
