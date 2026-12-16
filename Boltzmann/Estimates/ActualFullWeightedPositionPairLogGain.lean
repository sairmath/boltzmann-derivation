module

public import Boltzmann.Estimates.ActualFullIndexedPositionPairLogGain
public import Boltzmann.Estimates.ActualFullOriginalSupportLogBound

/-!
# Original full-source weighted position-pair gain

Locked arXiv:2408.07818v3, Proposition 9.2(4),
equation (9.20), and its complete proof on printed pages 75--78.

The weight is literally one on the CLOSED original pair-position event
of radius epsilon^(1-upsilon), and epsilon^upsilon outside. This specifies
the overlapping printed boundary clauses without claiming equivalence
of their values on that boundary. The original full molecule, original
Q, supplied ordered four-slot pair, O exclusions, real D and ALL-edge
support are unchanged. There is no near-event premise on the input Q.

The near and far observables acquire genuine raw-source L1 from the
proved indexed pair-position gain and original full-source support bound.
Only then is their sum identified with the weighted observable and the
signed triangle inequality applied. The maximum of their actual real
logarithmic exponents accommodates arbitrary real Cx and Cv. The explicit
threshold, depending only on d and tau, ensures abs(log epsilon)>=2;
the factor two from adding the two bounds is absorbed into one further
logarithmic power. Exactly one inverse natural epsilon power remains.

This is the regular-source FULL weighted pair-position case in dimension
at least two. No retained-fixed orientation, ambient essential-supremum
transfer, unrestricted Delta, complete Proposition 9.2/9.7 or Section 6
closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullWeightedPositionPairLogGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The concrete near-closed weight on every legal original position pair
is integrable and gains epsilon^upsilon. The threshold is fixed by d and
tau, and the sum's factor two is retained before logarithmic absorption. -/
theorem integrable_and_abs_associatedIntegral_le_weighted_position_pair_log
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
    (hsmall : epsilon ≤ Real.exp (-(max 2
      (max (ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ))
        (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 3)))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ input, |Q input| ≤ B)
    (support : ∀ input, Q input ≠ 0 →
      input.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ original : M.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).1 -
          centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm original)).2‖ ≤
          |Real.log epsilon| ^ Cv) :
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let edge : Fin 4 → M.Edge :=
      Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
    let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
      if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
          epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    Integrable (fun input => W input * Q input)
        (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
        (fun input => W input * Q input)| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^
            (max ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2)
              ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) + 1) := by
  have hd : 0 < d := by omega
  let Knear := ActualFullIndexedPositionPairLogGain.uniformPositionPairLogConstant d (tau.1 : ℝ)
  let Kfar := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3
  let K := max Knear Kfar
  let L := |Real.log epsilon|
  let a := epsilon ^ upsilon
  let p := max ((d : ℝ) * (Cx + Cv) + ((d : ℝ) + 1) * max 0 Cv + 2)
    ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1)
  let A := (epsilon ^ (d - 1))⁻¹ * (a * B)
  have smallNear : epsilon ≤ Real.exp (-(max 1 Knear)) :=
    hsmall.trans (Real.exp_le_exp.mpr
      (neg_le_neg (max_le_max (by norm_num : (1 : ℝ) ≤ 2) (le_max_left Knear Kfar))))
  have smallFar : epsilon ≤ Real.exp (-(max 1 Kfar)) :=
    hsmall.trans (Real.exp_le_exp.mpr
      (neg_le_neg (max_le_max (by norm_num : (1 : ℝ) ≤ 2) (le_max_right Knear Kfar))))
  have logarithm : Real.log epsilon ≤ -(max 2 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 2 K ≤ L :=
    (by linarith : max 2 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have logTwo : 2 ≤ L := (le_max_left 2 K).trans max_le_log
  have logOne : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 2).trans logTwo
  have logPositive : 0 < L := zero_lt_one.trans_le logOne
  have aNonnegative : 0 ≤ a := Real.rpow_nonneg he.le upsilon
  have aBNonnegative : 0 ≤ a * B := mul_nonneg aNonnegative hB
  have ANonnegative : 0 ≤ A :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg he.le _)) aBNonnegative
  let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let near : Set (Definition73RealAssociatedVariables d M) :=
    {input | ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
      (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
      epsilon ^ (1 - upsilon)}
  have nearMeasurable : MeasurableSet near := by
    have positionMeasurable (slot : Fin 4) : Measurable (fun input :
        Definition73RealAssociatedVariables d M =>
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge slot))).1) :=
      ((measurable_pi_apply ((definition73FullStarEdgeEquiv hfull).symm (edge slot))).comp
        measurable_fst).fst
    exact measurableSet_le ((positionMeasurable i).sub (positionMeasurable j)).norm
      measurable_const
  let Qnear : Definition73RealAssociatedVariables d M → ℝ := near.indicator Q
  let Qfar : Definition73RealAssociatedVariables d M → ℝ :=
    nearᶜ.indicator (fun input => a * Q input)
  have nearObservableMeasurable : Measurable Qnear := hQ.indicator nearMeasurable
  have farObservableMeasurable : Measurable Qfar :=
    (measurable_const.mul hQ).indicator nearMeasurable.compl
  have nearBound (input : Definition73RealAssociatedVariables d M) : |Qnear input| ≤ B := by
    by_cases member : input ∈ near
    · simpa only [Qnear, Set.indicator_of_mem member] using bound input
    · simpa only [Qnear, Set.indicator_of_notMem member, abs_zero] using hB
  have farBound (input : Definition73RealAssociatedVariables d M) :
      |Qfar input| ≤ a * B := by
    by_cases member : input ∈ nearᶜ
    · simpa only [Qfar, Set.indicator_of_mem member, abs_mul,
        abs_of_nonneg aNonnegative] using
        mul_le_mul_of_nonneg_left (bound input) aNonnegative
    · simpa only [Qfar, Set.indicator_of_notMem member, abs_zero] using aBNonnegative
  have nearNonzero (input : Definition73RealAssociatedVariables d M)
      (nonzero : Qnear input ≠ 0) : Q input ≠ 0 ∧ input ∈ near := by
    have member : input ∈ near := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [Qnear, Set.indicator_of_mem member] using nonzero, member⟩
  have farNonzero (input : Definition73RealAssociatedVariables d M)
      (nonzero : Qfar input ≠ 0) : Q input ≠ 0 := by
    intro zero
    apply nonzero
    simp only [Qfar, Set.indicator_apply, zero, mul_zero, ite_self]
  have nearResult :=
    ActualFullIndexedPositionPairLogGain.integrable_and_abs_associatedIntegral_le_indexed_position_pair_log
      hd2 schedule hpath hfull presentations one bottom_shape i j hij hlegal layers tau he smallNear
      upsilon hupsilon Cx Cv centers Qnear nearObservableMeasurable B hB nearBound
      (fun input nonzero =>
        ⟨(support input (nearNonzero input nonzero).1).1,
          (support input (nearNonzero input nonzero).1).2,
          (nearNonzero input nonzero).2⟩)
  have farResult := ActualFullOriginalSupportLogBound.integrable_and_abs_associatedIntegral_le_log
    hd schedule hpath hfull presentations one bottom_shape layers tau he smallFar
    Cx Cv centers Qfar farObservableMeasurable (a * B) aBNonnegative farBound
    (fun input nonzero => support input (farNonzero input nonzero))
  let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
    if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
        epsilon ^ (1 - upsilon) then 1 else a
  have weighted_eq : (fun input => W input * Q input) =
      (fun input => Qnear input + Qfar input) := by
    funext input
    by_cases proximity :
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 -
          (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge j))).1‖ ≤
          epsilon ^ (1 - upsilon)
    · simp [W, Qnear, Qfar, near, proximity]
    · simp [W, Qnear, Qfar, near, proximity]
  have associated_add :
      schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
          (fun input => Qnear input + Qfar input) =
        schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qnear +
        schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qfar := by
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
    rw [integral_add nearResult.1 farResult.1, mul_add]
  have promote (q : ℝ) (hq : q ≤ p) : A * L ^ q ≤ A * L ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne hq) ANonnegative
  have nearEstimate :
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qnear| ≤
        A * L ^ p := nearResult.2.trans (promote _ (le_max_left _ _))
  have farEstimate :
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qfar| ≤
        A * L ^ p := farResult.2.trans (promote _ (le_max_right _ _))
  have power : L ^ (p + 1) = L ^ p * L := by
    rw [Real.rpow_add logPositive, Real.rpow_one]
  have doubled : 2 * L ^ p ≤ L ^ (p + 1) := by
    calc
      _ ≤ L * L ^ p :=
        mul_le_mul_of_nonneg_right logTwo (Real.rpow_nonneg logPositive.le _)
      _ = _ := by rw [power]; ring
  change Integrable (fun input => W input * Q input)
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
      (fun input => W input * Q input)| ≤ A * L ^ (p + 1)
  rw [weighted_eq]
  refine ⟨nearResult.1.add farResult.1, ?_⟩
  rw [associated_add]
  calc
    _ ≤ |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qnear| +
        |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qfar| :=
      abs_add_le _ _
    _ ≤ A * L ^ p + A * L ^ p := add_le_add nearEstimate farEstimate
    _ = A * (2 * L ^ p) := by ring
    _ ≤ A * L ^ (p + 1) := mul_le_mul_of_nonneg_left doubled ANonnegative

end

end Boltzmann.Molecule.ActualFullWeightedPositionPairLogGain
