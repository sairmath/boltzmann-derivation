module

public import Boltzmann.Estimates.Prop1217ActualThirtyThreeASupportedPointwiseGain

/-!
# Context-dependent tests at arbitrary measurable actual 33A native boundaries

Choose the SAME supported actual terminal kernel before any context,
boundary reader or test. Its genuine EVERY-input estimate applies to each
section of a jointly measurable context/state test at a measurable boundary
reader. The amplitude may depend on context, and an arbitrary outer measure
and nonnegative weight retain that complete dependence in the lower-integral
bound, including infinite outer integrals and singular boundary laws.

Finite native absolute integrals are proved before the real-to-lower
conversion. No AE law is traced, no independent context/state product is
asserted, and the outer measure is NOT identified with an actual ancestor
source. That source-composition obligation remains separate. The original
native joint law, contact/readback, threshold, full exponent and events remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem contextual_weighted_gain
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (K : Kernel X Y) (Q : X × Y → ℝ)
    (E : ℝ) (C : X → ℝ) (hE : 0 ≤ E)
    (gain : ∀ x, Integrable (fun y => Q (x, y)) (K x) ∧
      E * (∫⁻ y, ENNReal.ofReal |Q (x, y)| ∂K x).toReal ≤ C x)
    (W : X → ℝ≥0∞) :
    ENNReal.ofReal E * (∫⁻ x, W x * ∫⁻ y, ENNReal.ofReal |Q (x, y)| ∂K x ∂mu) ≤
      ∫⁻ x, W x * ENNReal.ofReal (C x) ∂mu := by
  have mass (x : X) : ENNReal.ofReal E *
      (∫⁻ y, ENNReal.ofReal |Q (x, y)| ∂K x) ≤ ENNReal.ofReal (C x) := by
    have finite : (∫⁻ y, ENNReal.ofReal |Q (x, y)| ∂K x) ≠ ∞ := by
      have h := (hasFiniteIntegral_iff_norm (fun y => Q (x, y))).mp (gain x).1.hasFiniteIntegral
      simpa only [Real.norm_eq_abs] using h.ne
    calc
      _ = ENNReal.ofReal (E * (∫⁻ y, ENNReal.ofReal |Q (x, y)| ∂K x).toReal) := by
        rw [ENNReal.ofReal_mul hE, ENNReal.ofReal_toReal finite]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (gain x).2
  calc
    _ = ∫⁻ x, W x * (ENNReal.ofReal E *
        ∫⁻ y, ENNReal.ofReal |Q (x, y)| ∂K x) ∂mu := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro x
      ac_rfl
    _ ≤ _ := lintegral_mono fun x => mul_le_mul_right (mass x) (W x)

/-- One supported actual 33A native kernel controls complete joint tests
at every measurable context-dependent boundary, with arbitrary outer weights. -/
theorem q1217_actual_terminal_thirtyThreeA_context_kernel_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular) :
    let target := terminalData tree terminal
    ∃ (F G : target.incidence.Atom) (firstPort secondPort : target.incidence.Port),
      F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
      target.incidence.portAtom firstPort = F ∧ target.incidence.portAtom secondPort = G ∧
      target.incidence.edgeForm (target.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      target.incidence.edgeForm (target.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      target.incidence.portEdge firstPort ≠ target.incidence.portEdge secondPort ∧
      (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge firstPort ∨ edge = target.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (p : target.incidence.Definition73AtomBranchPresentationFamily)
          (schedule : target.incidence.Definition73AtomLinearization),
        ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel K ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂K fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
              ∀ atom : target.incidence.Atom,
                state ∈ (p atom).definition73RegularContactStateSet epsilon) ∧
          ∀ (X : Type*) [MeasurableSpace X]
            (boundary : X → Definition73FixedPhaseConfiguration d target.incidence),
            Measurable boundary → ∀ (tau : PositiveLayerWidth),
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
              ∀ (Cstar : ℝ)
                (Q : X × Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : X → ℝ), (∀ x, 0 ≤ B x) →
                (∀ x state, |Q (x, state)| ≤ B x) →
                (∀ x state, Q (x, state) ≠ 0 →
                  (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
                (target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
                  ∀ x state, Q (x, state) ≠ 0 →
                    (epsilon ^ (1 - upsilon) ≤
                      max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                          (state.1 (target.incidence.portEdge secondPort)).1‖
                        ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                          (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
                      epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
                let output := fun x => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q (x, state) ∂K (boundary x)
                let bound := fun x => B x * epsilon ^ upsilon *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
                Measurable output ∧
                  (∀ x, Integrable (fun state => Q (x, state)) (K (boundary x)) ∧
                    |output x| ≤ bound x ∧
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      (∫⁻ state, ENNReal.ofReal |Q (x, state)| ∂K (boundary x)).toReal ≤ bound x) ∧
                  ∀ (mu : Measure X) (W : X → ℝ≥0∞),
                    ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                      (∫⁻ x, W x * ∫⁻ state, ENNReal.ofReal |Q (x, state)| ∂K (boundary x) ∂mu) ≤
                      ∫⁻ x, W x * ENNReal.ofReal (bound x) ∂mu := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, factory⟩ :=
    q1217_actual_terminal_thirtyThreeA_supported_pointwise_gain tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d hd2 epsilon he p schedule
  obtain ⟨K, hK, source, contact, gains⟩ := factory d hd2 epsilon he p schedule
  letI : IsSFiniteKernel K := hK
  refine ⟨K, hK, source, contact, ?_⟩
  intro X _ boundary hboundary tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
  let J := K.comap boundary hboundary
  letI : IsSFiniteKernel J := by dsimp only [J]; infer_instance
  have houtput : Measurable output :=
    measurable_const.mul (hQ.stronglyMeasurable.integral_kernel_prod_right' (κ := J)).measurable
  have pointwise (x : X) : Integrable (fun state => Q (x, state)) (K (boundary x)) ∧
      |output x| ≤ bound x ∧
      definition73AssociatedEpsilonFactor d target.incidence epsilon *
        (∫⁻ state, ENNReal.ofReal |Q (x, state)| ∂K (boundary x)).toReal ≤ bound x := by
    have hsection : Measurable (fun state => Q (x, state)) :=
      hQ.comp (measurable_const.prodMk measurable_id)
    have result := gains tau small upsilon hu Cstar (fun state => Q (x, state)) hsection
      (B x) (hB x) (bounded x) (support x)
      (cases.imp_right fun event state nonzero => event x state nonzero)
    exact result.2 (boundary x)
  refine ⟨houtput, pointwise, ?_⟩
  intro mu W
  exact contextual_weighted_gain mu J Q
    (definition73AssociatedEpsilonFactor d target.incidence epsilon) bound
    (by unfold definition73AssociatedEpsilonFactor; positivity)
    (fun x => ⟨(pointwise x).1, (pointwise x).2.2⟩) W

end

end Boltzmann.HardSphere
