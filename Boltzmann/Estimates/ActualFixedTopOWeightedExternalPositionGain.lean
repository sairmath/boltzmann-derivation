module

public import Boltzmann.Estimates.ActualFixedTopOExternalPositionEventGain
public import Boltzmann.Estimates.ActualOneFixedTopLayerBound

/-!
# Literal O external-position weights on the actual fixed-TOP0 source


Locked Proposition9.2(4), equation (9.20), and its complete proof,
printed pages 75--78. The original incident edge is chosen before the
test varies and is neither fixed TOP0 nor its serial BOTTOM0. The
external center is arbitrary. The weight is one on the CLOSED near set
and epsilon^upsilon on its complement. This chooses the near value at
the overlap of the printed boundary clauses; their two values are not
asserted equal.

The SAME measurable original Q has no near-support restriction. Its
near part belongs to the literal original O external-position event.
The chosen edge proves the extra event indicator equals that near test
EVERYWHERE. The actual event theorem gives the full-tube gain without
a two-witness loss; the event-free layer theorem controls the far part.
Both source L1 facts are derived before addition of signed integrals.

The exact maximum of the two complete REAL log exponents retains
negative Cv. The dimension/tau-only threshold makes |log epsilon| at
least two, absorbing the sum with one additional log power. Original
strict D, all phase boxes, fixed labels, signed clocks, native source
and associated epsilon normalization remain unchanged.

No added near support, arbitrary weight, source law, input L1, finite
source or ambient-AE trace premise is supplied. This covers legal O
external weights, not an excluded edge, an own-norm/profile identity,
arbitrary physical input or full Proposition9.2/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopOWeightedExternalPositionGain

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- A fixed original legal O edge and arbitrary external center have the
closed-near/far weighted bound without imposing near support on Q. -/
theorem integrable_and_abs_normalizedIntegral_le_O_weighted_external_position_log
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (edge : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
    (notTop : edge ≠ (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (notBottom : edge ≠ (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let nearCoefficient := sigma * c *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let baseCoefficient := 2 * (tau.1 : ℝ) * sigma * c
      epsilon ≤ Real.exp (-(max 2 (max nearCoefficient baseCoefficient))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (fixed : FixedTopPhase d M) (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      ∀ original : M.Edge,
        ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    Integrable (fun state => W state * Q state)
        (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, W state * Q state
          ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^
          (max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1) + 1) := by
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let Knear := sigma * c *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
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
  let near : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
  have nearMeasurable : MeasurableSet near :=
    measurableSet_le (by fun_prop) measurable_const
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
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | ∃ e : M.Edge, e ∈ M.edgesAtAtom atom ∧
      e ≠ (presentations atom).topEdgeAtSlot 0 ∧
      e ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
      ‖(state.1 e).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
  have nearSelected : event.indicator Qnear = Qnear := by
    funext state
    by_cases member : state ∈ event
    · exact Set.indicator_of_mem member Qnear
    · have zero : Qnear state = 0 := by
        by_contra nonzero
        exact member ⟨edge, incident, notTop, notBottom, (nearNonzero state nonzero).2⟩
      rw [Set.indicator_of_notMem member Qnear, zero]
  have selectedResult :=
    ActualFixedTopOExternalPositionEventGain.integrable_and_abs_normalizedIntegral_le_O_external_position_event_log
      hd schedule hpath presentations one top_shape fixed_shape hO layers tau
      he smallNear upsilon hupsilon fixed Cx Cv centers center Qnear nearObservableMeasurable B hB nearBound
      (fun state nonzero => support state (nearNonzero state nonzero).1)
  have nearResult : Integrable Qnear
        (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * max 0 Cv + 2) := by
    change Integrable (event.indicator Qnear) _ ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, event.indicator Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * max 0 Cv + 2) at selectedResult
    simpa only [nearSelected] using selectedResult
  have farResult :=
    ActualOneFixedTopLayerBound.integrable_and_abs_normalizedIntegral_le_layer_log
      hd schedule hpath presentations one top_shape fixed_shape layers tau he smallFar
      fixed Cx Cv centers Qfar farObservableMeasurable (a * B) aBNonnegative farBound
      (fun state nonzero => support state (farNonzero state nonzero))
  let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
    if ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)
      then 1 else a
  have weighted_eq : (fun state => W state * Q state) =
      (fun state => Qnear state + Qfar state) := by
    funext state
    by_cases proximity : ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)
    · simp [W, Qnear, Qfar, near, proximity]
    · simp [W, Qnear, Qfar, near, proximity]
  have normalized_add :
      definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Qnear state + Qfar state
            ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
        definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) +
        definition73AssociatedEpsilonFactor d M epsilon *
          (∫ state, Qfar state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) := by
    rw [integral_add nearResult.1 farResult.1, mul_add]
  have promote (q : ℝ) (hq : q ≤ p) : (a * B) * L ^ q ≤ (a * B) * L ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne hq) aBNonnegative
  have nearEstimate :
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        (a * B) * L ^ p := nearResult.2.trans (promote _ (le_max_left _ _))
  have farEstimate :
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Qfar state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        (a * B) * L ^ p := farResult.2.trans (promote _ (le_max_right _ _))
  have power : L ^ (p + 1) = L ^ p * L := by
    rw [Real.rpow_add logPositive p 1, Real.rpow_one]
  have doubled : 2 * L ^ p ≤ L ^ (p + 1) := by
    calc
      _ ≤ L * L ^ p :=
        mul_le_mul_of_nonneg_right logTwo (Real.rpow_nonneg logPositive.le _)
      _ = _ := by rw [power]; ring
  change Integrable (fun state => W state * Q state)
      (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
    |definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, W state * Q state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
      (a * B) * L ^ (p + 1)
  rw [weighted_eq]
  refine ⟨nearResult.1.add farResult.1, ?_⟩
  rw [normalized_add]
  calc
    _ ≤ |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| +
        |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Qfar state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| :=
      abs_add_le _ _
    _ ≤ (a * B) * L ^ p + (a * B) * L ^ p := add_le_add nearEstimate farEstimate
    _ = (a * B) * (2 * L ^ p) := by ring
    _ ≤ (a * B) * L ^ (p + 1) := mul_le_mul_of_nonneg_left doubled aBNonnegative

end

end Boltzmann.Molecule.ActualFixedTopOWeightedExternalPositionGain
