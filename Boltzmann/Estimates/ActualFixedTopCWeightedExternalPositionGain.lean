module

public import Boltzmann.Estimates.ActualFixedTopCExternalPositionEventGain
public import Boltzmann.Estimates.ActualOneFixedTopLayerBound

/-!
# Original C external-position weights on the actual fixed-TOP0 source


Locked Proposition 9.2(4), equation (9.20), and its complete proof,
printed pages 75--78. One ORIGINAL incident edge other than TOP0 is
chosen before Q, and the external center is arbitrary. The weight is
one on the CLOSED near set and epsilon^upsilon on its complement.
This declares the overlapping printed boundary convention explicitly.

There is no near-support premise on the SAME original Q. Its near
restriction belongs to the literal original non-TOP0 external event.
The actual-source event estimate derives near L1 and the event-free
layer estimate derives far L1 BEFORE their signed integrals are added.
The maximum of the two complete REAL log exponents preserves negative
Cv. One extra logarithm absorbs two; max3 retains the near threshold.

Original fixed TOP0, labels, signed clocks, strict D, all phase boxes,
actual source and epsilon normalization remain unchanged. No extra
fixed speed, finite mass, input L1, source law or ambient-AE premise is
supplied. This C-only weighted external estimate is not an O result,
own-norm/profile theorem, physical operation identity or full P9.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopCWeightedExternalPositionGain

open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- Every original C incident edge other than fixed TOP0 has the closed-near/far
external-position weighted estimate, for arbitrary center and unrestricted
near/far support of Q inside its original D and phase boxes. -/
theorem integrable_and_abs_normalizedIntegral_le_C_weighted_external_position_log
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
    (edge : M.Edge)
    (incident : edge ∈ M.edgesAtAtom (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
    (notTop : edge ≠ (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall :
      let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
      let c := (Estimates.euclideanBallVolumeConstant d).toReal
      let normalCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
      let perpendicularCoefficient := sigma *
        (4 * c + (2 : ℝ) ^ (2 * d - 1) *
          (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let fullCoefficient := sigma * c *
        (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
      let nearCoefficient := max normalCoefficient (max perpendicularCoefficient fullCoefficient)
      let baseCoefficient := 2 * (tau.1 : ℝ) * sigma * c
      epsilon ≤ Real.exp (-(max 3 (max nearCoefficient baseCoefficient))))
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
          (max (((d : ℝ) + 1) * max 0 Cv + 3) (((d : ℝ) + 1) * Cv + 1) + 1) := by
  let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
  let c := (Estimates.euclideanBallVolumeConstant d).toReal
  let Knormal := sigma *
    (4 * c + (2 : ℝ) ^ (d + 1) * (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
  let Kperp := sigma *
    (4 * c + (2 : ℝ) ^ (2 * d - 1) *
      (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let Kfull := sigma * c *
    (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
  let Knear := max Knormal (max Kperp Kfull)
  let Kfar := 2 * (tau.1 : ℝ) * sigma * c
  let K := max Knear Kfar
  let L := |Real.log epsilon|
  let a := epsilon ^ upsilon
  let p := max (((d : ℝ) + 1) * max 0 Cv + 3) (((d : ℝ) + 1) * Cv + 1)
  have smallNear : epsilon ≤ Real.exp (-(max 3 Knear)) :=
    hsmall.trans (Real.exp_le_exp.mpr
      (neg_le_neg (max_le_max (le_refl 3) (le_max_left Knear Kfar))))
  have smallFar : epsilon ≤ Real.exp (-(max 1 Kfar)) :=
    hsmall.trans (Real.exp_le_exp.mpr
      (neg_le_neg (max_le_max (by norm_num : (1 : ℝ) ≤ 3) (le_max_right Knear Kfar))))
  have logarithm : Real.log epsilon ≤ -(max 3 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have max_le_log : max 3 K ≤ L :=
    (by linarith : max 3 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have logTwo : 2 ≤ L := (by norm_num : (2 : ℝ) ≤ 3).trans ((le_max_left 3 K).trans max_le_log)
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
        ‖(state.1 e).1 - center‖ ≤ epsilon ^ (1 - upsilon)}
  have nearSelected : event.indicator Qnear = Qnear := by
    funext state
    by_cases member : state ∈ event
    · exact Set.indicator_of_mem member Qnear
    · have zero : Qnear state = 0 := by
        by_contra nonzero
        exact member ⟨edge, incident, notTop, (nearNonzero state nonzero).2⟩
      rw [Set.indicator_of_notMem member Qnear, zero]
  have selectedResult :=
    ActualFixedTopCExternalPositionEventGain.integrable_and_abs_normalizedIntegral_le_C_external_position_event_log
      hd schedule hpath presentations one top_shape fixed_shape hC layers tau
      he smallNear upsilon hupsilon fixed Cx Cv centers center Qnear nearObservableMeasurable B hB nearBound
      (fun state nonzero => support state (nearNonzero state nonzero).1)
  have nearResult : Integrable Qnear
        (retainedFixedTopKernel schedule hpath presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * max 0 Cv + 3) := by
    change Integrable (event.indicator Qnear) _ ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, event.indicator Qnear state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed| ≤
        epsilon ^ upsilon * B * L ^ (((d : ℝ) + 1) * max 0 Cv + 3) at selectedResult
    simpa only [nearSelected] using selectedResult
  have farResult :=
    ActualOneFixedTopLayerBound.integrable_and_abs_normalizedIntegral_le_layer_log
      (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape layers tau he smallFar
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

end Boltzmann.Molecule.ActualFixedTopCWeightedExternalPositionGain
