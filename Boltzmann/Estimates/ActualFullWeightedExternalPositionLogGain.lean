module

public import Boltzmann.Estimates.ActualFullExternalPositionLogGain
public import Boltzmann.Estimates.ActualFullOriginalSupportLogBound

/-!
# Original full-source weighted external-position gain

Locked arXiv:2408.07818v3, Proposition 9.2(4),
equation (9.20), and the complete proof on printed pages 75--78.

The weight is literally one on the CLOSED original position ball of
radius epsilon^(1-upsilon), and epsilon^upsilon outside. This makes the
overlapping printed boundary clauses unambiguous without claiming their
equivalence at the boundary. The original full molecule, original Q,
canonical four-slot index, real D and ALL-edge support remain unchanged.
There is no near-event restriction on the input Q.

The near and far observables obtain genuine raw-source L1 from the proved
external-position gain and original full-source support bound respectively.
Their sum is exactly the weighted observable. Linearity applies only after
both L1 results, and the signed triangle inequality retains both terms.
The real exponent is the maximum of the two actual exponents, so neither
Cx nor Cv needs a sign assumption. The fixed-d/tau threshold ensures
|log epsilon|>=2; the factor two from addition is absorbed into one further
logarithmic power. The original single natural-power inverse epsilon and
real-power gain are retained as a product.

This is the regular-source full external-position weighted case only;
no weighted pair-position, retained-fixed, unrestricted Delta, complete
Proposition 9.2/9.7 or Section 6 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullWeightedExternalPositionLogGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The concrete near-closed weight at any supplied original full-source
position is integrable and gains epsilon^upsilon. The threshold depends
only on the fixed dimension and tau, and the maximum exponent preserves
arbitrary real Cx and Cv without discarding the sum's factor two. -/
theorem integrable_and_abs_associatedIntegral_le_weighted_external_position_log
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
    (i : Fin 4) (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 2
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (Cx Cv : ℝ) (centers : M.Edge → Position d) (xStar : Position d)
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
      if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
          epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    Integrable (fun input => W input * Q input)
        (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
        (fun input => W input * Q input)| ≤
        (epsilon ^ (d - 1))⁻¹ * (epsilon ^ upsilon * B) *
          |Real.log epsilon| ^
            (max ((2 * (d : ℝ) + 1) * Cv)
              ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv) + 2) := by
  let K := 2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
    (Estimates.euclideanBallVolumeConstant d).toReal ^ 3
  let L := |Real.log epsilon|
  let a := epsilon ^ upsilon
  let p := max ((2 * (d : ℝ) + 1) * Cv)
    ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv)
  let A := (epsilon ^ (d - 1))⁻¹ * (a * B)
  have small : epsilon ≤ Real.exp (-(max 1 K)) :=
    hsmall.trans (Real.exp_le_exp.mpr
      (neg_le_neg (max_le_max (by norm_num : (1 : ℝ) ≤ 2) le_rfl)))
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
      xStar‖ ≤ epsilon ^ (1 - upsilon)}
  have nearMeasurable : MeasurableSet near := by
    have positionMeasurable : Measurable (fun input :
        Definition73RealAssociatedVariables d M =>
        (input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1) :=
      ((measurable_pi_apply ((definition73FullStarEdgeEquiv hfull).symm (edge i))).comp
        measurable_fst).fst
    exact measurableSet_le (positionMeasurable.sub measurable_const).norm measurable_const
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
    ActualFullExternalPositionLogGain.integrable_and_abs_associatedIntegral_le_external_position_log
      hd schedule hpath hfull presentations one bottom_shape i layers tau he small
      upsilon hupsilon Cx Cv centers xStar Qnear nearObservableMeasurable B hB nearBound
      (fun input nonzero =>
        ⟨(support input (nearNonzero input nonzero).1).1,
          (support input (nearNonzero input nonzero).1).2,
          (nearNonzero input nonzero).2⟩)
  have farResult := ActualFullOriginalSupportLogBound.integrable_and_abs_associatedIntegral_le_log
    hd schedule hpath hfull presentations one bottom_shape layers tau he small
    Cx Cv centers Qfar farObservableMeasurable (a * B) aBNonnegative farBound
    (fun input nonzero => support input (farNonzero input nonzero))
  let W : Definition73RealAssociatedVariables d M → ℝ := fun input =>
    if ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
        epsilon ^ (1 - upsilon) then 1 else a
  have weighted_eq : (fun input => W input * Q input) =
      (fun input => Qnear input + Qfar input) := by
    funext input
    by_cases proximity :
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm (edge i))).1 - xStar‖ ≤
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
  have promote (q : ℝ) (hq : q ≤ p) : A * L ^ (q + 1) ≤ A * L ^ (p + 1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le logOne (by linarith : q + 1 ≤ p + 1)) ANonnegative
  have nearEstimate :
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qnear| ≤
        A * L ^ (p + 1) :=
    nearResult.2.trans (promote _ (le_max_left _ _))
  have farEstimate :
      |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qfar| ≤
        A * L ^ (p + 1) :=
    farResult.2.trans (promote _ (le_max_right _ _))
  have power : L ^ (p + 2) = L ^ (p + 1) * L := by
    rw [show p + 2 = (p + 1) + 1 by ring, Real.rpow_add logPositive, Real.rpow_one]
  have doubled : 2 * L ^ (p + 1) ≤ L ^ (p + 2) := by
    calc
      _ ≤ L * L ^ (p + 1) :=
        mul_le_mul_of_nonneg_right logTwo (Real.rpow_nonneg logPositive.le _)
      _ = _ := by rw [power]; ring
  change Integrable (fun input => W input * Q input)
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) ∧
    |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
      (fun input => W input * Q input)| ≤ A * L ^ (p + 2)
  rw [weighted_eq]
  refine ⟨nearResult.1.add farResult.1, ?_⟩
  rw [associated_add]
  calc
    _ ≤ |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qnear| +
        |schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Qfar| :=
      abs_add_le _ _
    _ ≤ A * L ^ (p + 1) + A * L ^ (p + 1) := add_le_add nearEstimate farEstimate
    _ = A * (2 * L ^ (p + 1)) := by ring
    _ ≤ A * L ^ (p + 2) := mul_le_mul_of_nonneg_left doubled ANonnegative

end

end Boltzmann.Molecule.ActualFullWeightedExternalPositionLogGain
