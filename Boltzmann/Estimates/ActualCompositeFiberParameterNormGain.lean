module

public import Boltzmann.Estimates.ActualCompositeSharpAmbientNormGain

/-!
# Original C-event support with fixed-fiber-dependent external parameters


Locked Proposition9.2(1)/(9.14)--(9.15), printed77--78, explicitly permits
the external center to coincide with the retained fixed position. Here
the clock center and position center may be arbitrary functions of the
actual fixed-bottom reader. On each original singular source that reader
equals the fiber parameter almost everywhere, by the proved source law.
Thus the original Q equals its fiber-specific event restriction SOURCE-AE.
No ambient-AE fact is transferred to a singular source. The same original
continuous compact Q has a measurable normalized output and its OWN
ambient-norm gain. No measurability of the parameter functions is needed:
the final integrand is Q, not a parameterized test family. This remains
the actual one-C retained-bottom source, not unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCompositeFiberParameterNormGain

open MeasureTheory RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Source readback removes the fixed-external-parameter restriction while
retaining the original supported Q, its own norm and every fixed tuple. -/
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 2)
    (tstar : FixedBottomPhase d M → ℝ)
    (center : FixedBottomPhase d M → Position d)
    (Cx Cv : ℝ) (centers : M.Edge → Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
      state ∈ ActualCompositeWeakEvent.event
        (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
        (epsilon ^ upsilon) (epsilon ^ (1 - upsilon))
        (tstar (fixedBottomReader state)) (center (fixedBottomReader state))) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
      ∫ state, Q state ∂source fixed
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
        (((d : ℝ) + 1) * max 0 Cv + 2))
    let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
    MemLp Q ∞ rawAmbient ∧ Measurable output ∧
      (∀ fixed, Integrable Q (source fixed) ∧
        |output fixed| ≤ gain * lpNorm Q ∞ rawAmbient) ∧
      eLpNorm output ∞ (volume : Measure (FixedBottomPhase d M)) ≤
        ENNReal.ofReal gain * eLpNorm Q ∞ rawAmbient := by
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d M |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let p := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let source := retainedFixedBottomKernel (d := d) schedule presentations epsilon
  let output := fun fixed => definition73AssociatedEpsilonFactor d M epsilon *
    ∫ state, Q state ∂source fixed
  let P := max (((d : ℝ) + 1) * Cv + 1)
    (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
      (((d : ℝ) + 1) * max 0 Cv + 2))
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
  let B := lpNorm Q ∞ rawAmbient
  have sharpEq : timeEvent.indicator Q = Q := by
    funext state
    by_cases member : state ∈ timeEvent
    · exact Set.indicator_of_mem member Q
    · have zero : Q state = 0 := by
        by_contra nonzero
        exact member (support state nonzero).1
      rw [Set.indicator_of_notMem member Q, zero]
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d M layers tau Q continuousQ compactQ
  change MemLp (timeEvent.indicator Q) ∞ rawAmbient ∧
    ∀ state, |timeEvent.indicator Q state| ≤ lpNorm (timeEvent.indicator Q) ∞ rawAmbient
    at ambientFacts
  rw [sharpEq] at ambientFacts
  have measurableOutput : Measurable output :=
    measurable_const.mul continuousQ.measurable.stronglyMeasurable.integral_kernel.measurable
  have pointwise (fixed : FixedBottomPhase d M) :
      Integrable Q (source fixed) ∧ |output fixed| ≤ gain * B := by
    let event := ActualCompositeWeakEvent.event p
      (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) (tstar fixed) (center fixed)
    have equalOnSource : event.indicator Q =ᵐ[source fixed] Q := by
      filter_upwards [retainedFixedBottomKernel_ae_readback
        schedule hpath presentations epsilon fixed] with state readback
      by_cases nonzero : Q state ≠ 0
      · have member : state ∈ event := by
          simpa only [event, p, readback] using (support state nonzero).2.2
        exact Set.indicator_of_mem member Q
      · have zero : Q state = 0 := not_ne_iff.mp nonzero
        by_cases member : state ∈ event
        · exact Set.indicator_of_mem member Q
        · rw [Set.indicator_of_notMem member Q, zero]
    have estimate :=
      ActualCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_composite_event_log
        hd schedule hpath presentations one bottom_shape fixed_shape hC layers tau he hsmall
        upsilon hupsilon fixed (tstar fixed) (center fixed) Cx Cv centers Q continuousQ.measurable
        B lpNorm_nonneg ambientFacts.2
        (fun state nonzero => ⟨(support state nonzero).1, (support state nonzero).2.1⟩)
    change Integrable (event.indicator Q) (source fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, event.indicator Q state ∂source fixed| ≤
        epsilon ^ upsilon * B * |Real.log epsilon| ^ (P + 1) at estimate
    refine ⟨estimate.1.congr equalOnSource, ?_⟩
    rw [integral_congr_ae equalOnSource] at estimate
    exact estimate.2.trans_eq (by dsimp only [gain]; ring)
  refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
  have bounded : eLpNorm output ∞ (volume : Measure (FixedBottomPhase d M)) ≤
      ENNReal.ofReal (gain * B) := by
    rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    exact Filter.Eventually.of_forall fun fixed => by
      simpa only [Real.norm_eq_abs] using (pointwise fixed).2
  have scalar : ENNReal.ofReal (gain * B) =
      ENNReal.ofReal gain * eLpNorm Q ∞ rawAmbient := by
    rw [mul_comm gain B, ENNReal.ofReal_mul lpNorm_nonneg]
    rw [ofReal_lpNorm ambientFacts.1, mul_comm]
  exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualCompositeFiberParameterNormGain
