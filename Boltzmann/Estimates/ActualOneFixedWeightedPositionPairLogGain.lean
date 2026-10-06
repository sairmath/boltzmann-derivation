module

public import Boltzmann.Estimates.ActualIndexedPositionPairLogGain
public import Boltzmann.Estimates.ActualOneFixedOriginalSupportLogBound

/-!
# Original one-fixed-bottom weighted position-pair gain

Locked arXiv:2408.07818v3, Proposition 9.2(4),
equation (9.20), and the complete proof on printed pages 75--78.

For the original retained first-fixed-bottom source, the weight is one
on the CLOSED original pair-position event of radius epsilon^(1-upsilon),
and epsilon^upsilon outside. This specifies the overlapping printed
boundary clauses without claiming equality of their values there. The
arbitrary supplied fixed tuple, ordered canonical pair, O exclusions,
original real time domain D, ALL-edge support and real test are unchanged.
The original test is not assumed to be supported on the near event.

The near observable inherits raw-source L1 and its gain from the actual
indexed position-pair theorem. The far observable inherits raw-source L1
from the original event-free support estimate, with bound epsilon^upsilon*B.
The normalized integral is split only after both L1 conclusions. The
maximum of the two actual real exponents retains arbitrary real Cv;
the factor two from adding the estimates is absorbed using abs(log epsilon)
at least two and one further logarithmic power. The threshold depends
only on d and tau, not the fixed tuple, pair, test or its support centers.

The result has NO extra inverse epsilon factor. It proves only this
regular retained-bottom-source weighted position-pair case for d>=2,
not other fixed orientations, ambient essential-supremum transfer,
unrestricted Delta, complete Proposition 9.2/9.7 or Section 6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedWeightedPositionPairLogGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- The near-closed weight on every legal original position pair gives
genuine retained-source L1 and an epsilon gain, uniformly for the original
fixed tuple, with an explicit fixed-d/tau threshold and real exponents. -/
theorem integrable_and_abs_normalizedIntegral_le_weighted_position_pair_log
    {M : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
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
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
      ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let fullCoefficient := sigma * c *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let normalCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
      let perpendicularCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (2 * d - 1) *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let pairCoefficient := max fullCoefficient (max normalCoefficient perpendicularCoefficient)
      let baseCoefficient := 2 * (tau.1 : ℝ) * sigma * c
      epsilon ≤ Real.exp (-(max 2 (max pairCoefficient baseCoefficient))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedBottomPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ original : M.Edge,
        ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let edge : Fin 4 → M.Edge :=
      Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
    let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    Integrable (fun state => W state * Q state)
        (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, W state * Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^
          (max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1) + 1) := by
  have hd : 0 < d := by omega
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let fullCoefficient := sigma * c *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let normalCoefficient := sigma *
    (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let perpendicularCoefficient := sigma *
    (4 * c + (2 : ℝ) ^ (2 * d - 1) *
      (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let Knear := max fullCoefficient (max normalCoefficient perpendicularCoefficient)
  let Kfar := 2 * (tau.1 : ℝ) * sigma * c
  let K := max Knear Kfar
  let L := |Real.log epsilon|
  let a := epsilon ^ upsilon
  let p := max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1)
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
  let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let edge : Fin 4 → M.Edge :=
    Fin.append presentation.bottomEdgeAtSlot presentation.topEdgeAtSlot
  let near : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)}
  have nearMeasurable : MeasurableSet near := by
    have positionMeasurable (slot : Fin 4) : Measurable (fun state :
        Definition73AllEdgeRealAssociatedVariables d M => (state.1 (edge slot)).1) :=
      ((measurable_pi_apply (edge slot)).comp measurable_fst).fst
    exact measurableSet_le ((positionMeasurable i).sub (positionMeasurable j)).norm
      measurable_const
  let Qnear : Definition73AllEdgeRealAssociatedVariables d M → ℝ := near.indicator Q
  let Qfar : Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
    nearᶜ.indicator (fun state => a * Q state)
  have nearObservableMeasurable : Measurable Qnear := hQ.indicator nearMeasurable
  have farObservableMeasurable : Measurable Qfar :=
    (measurable_const.mul hQ).indicator nearMeasurable.compl
  have nearBound (state : Definition73AllEdgeRealAssociatedVariables d M) : |Qnear state| ≤ B := by
    by_cases member : state ∈ near
    · simpa only [Qnear, Set.indicator_of_mem member] using bound state
    · simpa only [Qnear, Set.indicator_of_notMem member, abs_zero] using hB
  have farBound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      |Qfar state| ≤ a * B := by
    by_cases member : state ∈ nearᶜ
    · simpa only [Qfar, Set.indicator_of_mem member, abs_mul,
        abs_of_nonneg aNonnegative] using
        mul_le_mul_of_nonneg_left (bound state) aNonnegative
    · simpa only [Qfar, Set.indicator_of_notMem member, abs_zero] using aBNonnegative
  have nearNonzero (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Qnear state ≠ 0) : Q state ≠ 0 ∧ state ∈ near := by
    have member : state ∈ near := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [Qnear, Set.indicator_of_mem member] using nonzero, member⟩
  have farNonzero (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Qfar state ≠ 0) : Q state ≠ 0 := by
    intro zero
    apply nonzero
    simp only [Qfar, Set.indicator_apply, zero, mul_zero, ite_self]
  have nearResult :=
    ActualIndexedPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_indexed_position_pair_log
      hd2 schedule hpath presentations one bottom_shape fixed_shape i j hij hlegal layers tau
      he smallNear upsilon hupsilon fixed Cx Cv centers Qnear nearObservableMeasurable B hB nearBound
      (fun state nonzero =>
        ⟨(support state (nearNonzero state nonzero).1).1,
          (support state (nearNonzero state nonzero).1).2,
          (nearNonzero state nonzero).2⟩)
  have farResult :=
    ActualOneFixedOriginalSupportLogBound.integrable_and_abs_normalizedIntegral_le_original_support_log
      hd schedule hpath presentations one bottom_shape fixed_shape layers tau he smallFar
      fixed Cx Cv centers Qfar farObservableMeasurable (a * B) aBNonnegative farBound
      (fun state nonzero => support state (farNonzero state nonzero))
  let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
    if ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)
      then 1 else a
  have weighted_eq : (fun state => W state * Q state) =
      (fun state => Qnear state + Qfar state) := by
    funext state
    by_cases proximity :
        ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)
    · simp [W, Qnear, Qfar, near, proximity]
    · simp [W, Qnear, Qfar, near, proximity]
  have normalized_add :
      definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Qnear state + Qfar state
            ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
        definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Qnear state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) +
        definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Qfar state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) := by
    rw [integral_add nearResult.1 farResult.1, mul_add]
  have promote (q : ℝ) (hq : q ≤ p) : (a * B) * L ^ q ≤ (a * B) * L ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne hq) aBNonnegative
  have nearEstimate :
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Qnear state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        (a * B) * L ^ p := nearResult.2.trans (promote _ (le_max_left _ _))
  have farEstimate :
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Qfar state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        (a * B) * L ^ p := farResult.2.trans (promote _ (le_max_right _ _))
  have power : L ^ (p + 1) = L ^ p * L := by
    rw [Real.rpow_add logPositive, Real.rpow_one]
  have doubled : 2 * L ^ p ≤ L ^ (p + 1) := by
    calc
      _ ≤ L * L ^ p :=
        mul_le_mul_of_nonneg_right logTwo (Real.rpow_nonneg logPositive.le _)
      _ = _ := by rw [power]; ring
  change Integrable (fun state => W state * Q state)
      (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, W state * Q state
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
      (a * B) * L ^ (p + 1)
  rw [weighted_eq]
  refine ⟨nearResult.1.add farResult.1, ?_⟩
  rw [normalized_add]
  calc
    _ ≤ |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Qnear state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| +
        |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Qfar state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| :=
      abs_add_le _ _
    _ ≤ (a * B) * L ^ p + (a * B) * L ^ p := add_le_add nearEstimate farEstimate
    _ = (a * B) * (2 * L ^ p) := by ring
    _ ≤ (a * B) * L ^ (p + 1) := mul_le_mul_of_nonneg_left doubled aBNonnegative

end

end Boltzmann.Molecule.ActualOneFixedWeightedPositionPairLogGain
