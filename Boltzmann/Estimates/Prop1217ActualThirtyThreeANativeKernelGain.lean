module

public import Boltzmann.Estimates.Prop1217NativeKernelFiniteTruncationGain
public import Boltzmann.Estimates.Definition93ActualThirtyThreeASignedNativeGain
public import Boltzmann.Molecule.Definition73RegularJointSigmaFinite

/-!
# Actual 33A native kernels have genuine measurable-test integral gains

Actual terminal geometry chooses both fixed ports before analytic inputs.
The independently constructed supported ALL-fixed kernel precedes the
arbitrary measurable test. Apply the original signed RN estimate to the
absolute test restricted to finite spanning sets of the ORIGINAL source.
Those weighted marginals are finite; the proved finite-truncation theorem
then supplies actual kernel L1 and the normalized real integral gain.

The result is native boundary-volume AE, with its measurable output and
native essential norm. No full-source L1, finite ALL-fixed marginal, fiber
bound, source identity or ambient essential-input trace is assumed. This
does not identify the actual ancestor joint source or canonical fixed tail.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_seven
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ →
      (terminalData tree terminal).incidence.IsRegular →
      (terminalData tree terminal).incidence.edgeCount = 7 := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape regular
      exact ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
        data wellFormed terminal shape regular
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape regular
      cases terminal with
      | inl terminal => exact ihFree terminal shape regular
      | inr terminal => exact ihFixed terminal shape regular

private theorem ae_abs_le_of_eLpNorm_top
    {X : Type*} [MeasurableSpace X] (mu : Measure X) (f : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (bound : eLpNorm f ∞ mu ≤ ENNReal.ofReal C) :
    ∀ᵐ x ∂mu, |f x| ≤ C := by
  replace bound := eLpNormEssSup_le_eLpNorm_top.trans bound
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := mu)] with x hx
  have realBound := ENNReal.toReal_le_of_le_ofReal hC (hx.trans bound)
  simpa using realBound

/-- The SAME actual 33A native joint kernel has kernel L1, normalized
signed integral gain and its essential output bound for bounded Borel
supported tests. All bounds are AE for native fixed-boundary volume. -/
theorem q1217_actual_terminal_thirtyThreeA_native_kernel_gain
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
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
              ∀ (Cstar : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                (∀ state, Q state ≠ 0 →
                  (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
                  state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau) →
                (target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
                  ∀ state, Q state ≠ 0 →
                    (epsilon ^ (1 - upsilon) ≤
                      max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                          (state.1 (target.incidence.portEdge secondPort)).1‖
                        ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                          (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
                      epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
                let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
                  ∫ state, Q state ∂K fixed
                let bound := B * epsilon ^ upsilon *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)
                Measurable output ∧
                  (∀ᵐ fixed ∂volume, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound) ∧
                  eLpNorm output ∞ volume ≤ ENNReal.ofReal bound := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, nativeGain⟩ :=
    ActualThirtyThreeASignedNativeGain.exists_original_fixed_ports_signed_native_gain
      target (terminalWellFormed tree terminal) regular shape
      (terminal_seven tree terminal shape regular)
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d hd epsilon he p schedule
  obtain ⟨K, hK, source, contact, weighted⟩ :=
    q1217_actual_terminal_thirtyThreeA_native_weighted_kernel
      tree terminal shape regular d (by omega) epsilon he p schedule
  letI : IsSFiniteKernel K := hK
  refine ⟨K, hK, source, contact, ?_⟩
  intro tau small upsilon hu Cstar Q hQ B hB bounded support cases output bound
  let mu := schedule.definition73ScheduledRegularJointMeasure (d := d) p epsilon
  letI : SigmaFinite mu := schedule.sigmaFinite_definition73ScheduledRegularJointMeasure
    (terminalWellFormed tree terminal).linePathWellFormed p epsilon
  let E := definition73AssociatedEpsilonFactor d target.incidence epsilon
  have hE : 0 < E := by unfold E definition73AssociatedEpsilonFactor; positivity
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have truncated := q1217_native_kernel_gain_of_finite_source_truncations mu volume
    (fun state => definition73RestrictFixedPhase d target.incidence state.1) K
    (fun P hP => (weighted P hP).2.2) Q hQ B bounded E bound hE hbound
  have actual : ∀ᵐ fixed ∂volume, Integrable Q (K fixed) ∧ |output fixed| ≤ bound ∧
      E * (∫⁻ state, ENNReal.ofReal |Q state| ∂K fixed).toReal ≤ bound := by
    have finiteGains : ∀ n : ℕ,
        let P := (spanningSets mu n).indicator (fun state => ENNReal.ofReal |Q state|)
        ∀ᵐ fixed ∂volume,
          E * (((mu.withDensity P).map
            (fun state => definition73RestrictFixedPhase d target.incidence state.1)).rnDeriv volume fixed).toReal ≤ bound := by
      intro n P
      let test := (spanningSets mu n).indicator (fun state => |Q state|)
      have htest : Measurable test := hQ.abs.indicator (measurableSet_spanningSets mu n)
      have nonnegative (state) : 0 ≤ test state := by
        by_cases member : state ∈ spanningSets mu n <;> simp [test, member]
      have testNonzero (state) (nonzero : test state ≠ 0) : Q state ≠ 0 := by
        intro zero
        by_cases member : state ∈ spanningSets mu n <;> simp [test, member, zero] at nonzero
      have testBound (state) : |test state| ≤ B := by
        by_cases member : state ∈ spanningSets mu n
        · simpa only [test, Set.indicator_of_mem member, abs_abs] using bounded state
        · simpa only [test, Set.indicator_of_notMem member, abs_zero] using hB
      have testSupport := fun state nonzero => support state (testNonzero state nonzero)
      have testCases : target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
          ∀ state, test state ≠ 0 →
            (epsilon ^ (1 - upsilon) ≤
              max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                  (state.1 (target.incidence.portEdge secondPort)).1‖
                ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                  (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
              epsilon ^ upsilon ≤ |state.2 F - state.2 G|) :=
        cases.imp_right fun event state nonzero => event state (testNonzero state nonzero)
      have gain := (nativeGain d p schedule hd epsilon he tau small upsilon hu
        Cstar test htest B hB testBound testSupport testCases).2
      have negative : (fun state => ENNReal.ofReal (-test state)) = 0 := by
        funext state
        exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (nonnegative state))
      have positive : (fun state => ENNReal.ofReal (test state)) = P := by
        funext state
        by_cases member : state ∈ spanningSets mu n <;> simp [test, P, member]
      rw [negative, withDensity_zero, Measure.map_zero, positive] at gain
      have pointwise := ae_abs_le_of_eLpNorm_top volume _ hbound gain
      filter_upwards [pointwise, Measure.rnDeriv_zero
        (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))] with fixed hx hz
      simp only [hz, Pi.zero_apply, ENNReal.toReal_zero, sub_zero] at hx
      exact (le_abs_self _).trans hx
    filter_upwards [truncated finiteGains] with fixed facts
    exact facts
  have measurableOutput : Measurable output :=
    measurable_const.mul hQ.stronglyMeasurable.integral_kernel.measurable
  refine ⟨measurableOutput, actual, ?_⟩
  rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (actual.mono fun fixed facts => by
    simpa only [Real.norm_eq_abs] using facts.2.1)

end

end Boltzmann.HardSphere
