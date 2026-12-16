module

public import Boltzmann.Estimates.ActualFixedTopOCompositeWeakEventGain
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Actual fixed-TOP0 O-composite output and the SAME sharp input norm


Locked Proposition9.2(1), all four alternatives (9.14) and bound (9.15),
printed75--78. Both original velocity and position pairs exclude the two
unordered O serial pairs. External positions exclude TOP0 AND BOTTOM0;
the signed clock and arbitrary external centers are unchanged.

The SAME continuous compact base Q cut by strict D is bounded at EVERY
raw point by its own finite UNSELECTED ambient norm. C1556 therefore
derives source L1 and the normalized output bound at EVERY fixed TOP0,
then global measurability and the native fixed-top essential bound.
The complete maximum of time, velocity and position REAL exponents is
retained, including negative Cv. Only the existing O max10 scalar
threshold is used, with positive dimension and free upsilon.

No numerical B, input L1, finite source or ambient-AE singular trace is
assumed; norm zero needs no division. This continuous compact sharp
subclass is not arbitrary physical Q, an excluded O serial pair,
unrestricted Delta/profile or full Proposition9.2/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedTopOCompositeSharpAmbientNormGain

open MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- A genuine own-norm bound for the SAME sharp test gives source L1,
measurable normalized output and its native fixed-top essential bound. -/
theorem measurable_output_and_ambient_norm_gain
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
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
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (tstar : ℝ) (center : Position d) (Cx Cv : ℝ) (centers : M.Edge → Position d)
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
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
        (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧
          ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
        (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
        (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧
          ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
    let selected := event.indicator sharpQ
    let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, selected state ∂source fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable selected (source fixed) ∧
        |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := timeEvent.indicator Q
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
      (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧
        ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
      (∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
        edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
      (∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
        edge' ∈ M.edgesAtAtom atom ∧
        ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
  let selected := event.indicator sharpQ
  let source := retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, selected state ∂source fixed
  let P := max (((d : ℝ) + 1) * Cv + 1)
    (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
  let B := lpNorm sharpQ ∞ rawAmbient
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have measurableTime : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
  have measurableVelocity : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧
          ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).2 - (state.1 edge').2‖) from by fun_prop) measurable_const)))
  have measurableExternal : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
          edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
          ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).1 - center‖) from by fun_prop) measurable_const)))
  have measurablePosition : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∃ edge edge' : M.Edge, edge ∈ M.edgesAtAtom atom ∧
          edge' ∈ M.edgesAtAtom atom ∧
          ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' ∧
          ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun edge => MeasurableSet.iUnion fun edge' =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_le
            (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
              ‖(state.1 edge).1 - (state.1 edge').1‖) from by fun_prop) measurable_const)))
  have measurableEvent : MeasurableSet event :=
    (measurableSet_le
      (show Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        |state.2 atom - tstar|) from by fun_prop) measurable_const).union
      (measurableVelocity.union
        (measurableExternal.union measurablePosition))
  have measurableSelected : Measurable selected := measurableSharp.indicator measurableEvent
  have measurableOutput : Measurable output :=
    measurable_const.mul measurableSelected.stronglyMeasurable.integral_kernel.measurable
  have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) := by
    have member : state ∈ timeEvent := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have original : Q state ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
    exact ⟨member, support state original member⟩
  have pointwise (fixed : FixedTopPhase d M) :
      Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
    have estimate :=
      ActualFixedTopOCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_O_composite_event_log
        hd schedule hpath presentations one top_shape fixed_shape hO layers tau he hsmall
        upsilon hupsilon fixed tstar center Cx Cv centers sharpQ measurableSharp
        B nonnegativeB ambientFacts.2 sharpSupport
    exact ⟨estimate.1, estimate.2.trans_eq (by dsimp only [gain]; ring)⟩
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  have bounded : eLpNorm output ∞ (volume : Measure (FixedTopPhase d M)) ≤
      ENNReal.ofReal (gain * B) := by
    rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall fun fixed => by
      simpa only [Real.norm_eq_abs] using (pointwise fixed).2
  have scalar : ENNReal.ofReal (gain * B) =
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    rw [mul_comm gain B, ENNReal.ofReal_mul nonnegativeB]
    change ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) * ENNReal.ofReal gain = _
    rw [ofReal_lpNorm ambientFacts.1, mul_comm]
  exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualFixedTopOCompositeSharpAmbientNormGain
