module

public import Boltzmann.Estimates.ActualOneFixedWeightedPositionPairLogGain
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Original weighted position-pair output with its own sharp ambient norm


Locked Proposition9.2(4)/(9.20), printed77--78. The original pair weight
is one on the CLOSED near-position event and epsilon^upsilon outside,
exactly as in the proved weighted pair provider. The ordered Fin4 pair,
both O exclusions, original signed clocks and all original edge labels
are retained. The test is the SAME sharp-D restriction of a continuous
compact base Q, and the bound uses that sharp test's OWN ambient norm.

The sharp norm controls every raw point by the existing open-domain
theorem; no ambient almost-everywhere inequality is restricted to a
singular source. Weighted source L1 is derived at every fixed tuple, and
kernel measurability gives the normalized output's native essential bound.
No source-L1 premise, supplied bound B, finite source, other fixed
orientation or unrestricted Delta interpretation is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualWeightedPositionPairAmbientNormGain

open Classical MeasureTheory RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The actual legal pair weight has source L1 at every fixed tuple and a
measurable normalized output controlled by the SAME sharp input norm. -/
theorem measurable_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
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
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau →
      ∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d M |
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q
    let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let edge : Fin 4 → M.Edge := Fin.append p.bottomEdgeAtSlot p.topEdgeAtSlot
    let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
      if ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)
        then 1 else epsilon ^ upsilon
    let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, W state * sharpQ state ∂source fixed
    let P := max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1)
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable (fun state => W state * sharpQ state) (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedBottomPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let edge : Fin 4 → M.Edge := Fin.append p.bottomEdgeAtSlot p.topEdgeAtSlot
  let W : Definition73AllEdgeRealAssociatedVariables d M → ℝ := fun state =>
    if ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)
      then 1 else epsilon ^ upsilon
  let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, W state * sharpQ state ∂source fixed
  let P := max (((d : ℝ) + 1) * max 0 Cv + 2) (((d : ℝ) + 1) * Cv + 1)
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
  let B := lpNorm sharpQ ∞ rawAmbient
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have measurableTime : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have positionMeasurable (slot : Fin 4) : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d M => (state.1 (edge slot)).1) :=
    ((measurable_pi_apply (edge slot)).comp measurable_fst).fst
  have measurableNear : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 (edge i)).1 - (state.1 (edge j)).1‖ ≤ epsilon ^ (1 - upsilon)} :=
    measurableSet_le ((positionMeasurable i).sub (positionMeasurable j)).norm measurable_const
  have measurableWeight : Measurable W :=
    Measurable.ite measurableNear measurable_const measurable_const
  have measurableWeighted : Measurable (fun state => W state * sharpQ state) :=
    measurableWeight.mul measurableSharp
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableWeighted.stronglyMeasurable.integral_kernel.measurable
  have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ original : M.Edge,
        ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
    exact ⟨member, support state original member⟩
  have pointwise (fixed : FixedBottomPhase d M) :
      Integrable (fun state => W state * sharpQ state) (source fixed) ∧
        |output fixed| ≤ gain * B := by
    have estimate :=
      ActualOneFixedWeightedPositionPairLogGain.integrable_and_abs_normalizedIntegral_le_weighted_position_pair_log
        hd schedule hpath presentations one bottom_shape fixed_shape i j hij hlegal layers tau
        he hsmall upsilon hupsilon fixed Cx Cv centers sharpQ measurableSharp
        B nonnegativeB ambientFacts.2 sharpSupport
    exact ⟨estimate.1, estimate.2.trans_eq (by dsimp only [gain]; ring)⟩
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  have bounded : eLpNorm output ∞ (volume : Measure (FixedBottomPhase d M)) ≤
      ENNReal.ofReal (gain * B) := by
    rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall fun fixed => by
      simpa only [Real.norm_eq_abs] using (pointwise fixed).2
  have normScalar : ENNReal.ofReal B = eLpNorm sharpQ ∞ rawAmbient :=
    ofReal_lpNorm ambientFacts.1
  have scalar : ENNReal.ofReal (gain * B) =
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    rw [mul_comm gain B, ENNReal.ofReal_mul nonnegativeB, normScalar, mul_comm]
  exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualWeightedPositionPairAmbientNormGain
