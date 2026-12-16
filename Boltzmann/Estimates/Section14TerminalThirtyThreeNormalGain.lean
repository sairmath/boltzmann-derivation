module

public import Boltzmann.Molecule.Section14TerminalTest
public import Boltzmann.Estimates.Section14SupportedThirtyThreeNormalGain

/-!
# The SAME original Section 14 test has actual 33A normal and good bounds

Choose the supported source before the complete original q and all other
terminal coordinates. The existing exact-fiber local-test producer retains
q, original strict clocks and all phase support. The normal estimate needs
no good event, log cutoff or smallness. The SAME source also keeps the
original far/time gain. Both statements hold at every inherited boundary.
Consumer: unselected and selected actual 33A factors in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality
open scoped ENNReal
noncomputable section

/-- The original observable itself, reassembled in one actual 33A terminal
fiber, has the native epsilon gain at its inherited fixed parameters. -/
theorem exists_terminal_thirtyThree_normal_and_gain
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
        ∀ (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
          (schedule : target.incidence.Definition73AtomLinearization),
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
              ∀ atom : target.incidence.Atom,
                state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
          (∀ (tau : PositiveLayerWidth) (radius R : ℝ), 0 ≤ R →
            ∀ (centers : target.incidence.Edge → Position d)
              (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
              Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
              (∀ state, q state ≠ 0 →
                let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                  (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ radius ∧ ‖(value.1 edge).2‖ ≤ R) →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : ∀ part : TerminalComponent tree,
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let coefficient := ENNReal.ofReal (2 * R) *
                  (collisionSphereMeasure d Set.univ * volume (Metric.closedBall (0 : Velocity d) R)) *
                  ENNReal.ofReal (tau.1 : ℝ)
                Integrable localQ native ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ coefficient ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ coefficient.toReal) ∧
          ∀ (tau : PositiveLayerWidth),
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
            ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
              (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
              Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
              (∀ state, q state ≠ 0 →
                let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                  (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ radius ∧
                  ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              (target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
                ∀ state, q state ≠ 0 →
                  let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
                    (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
                  epsilon ^ (1 - upsilon) ≤
                    max ‖(value.1 (target.incidence.portEdge firstPort)).1 -
                        (value.1 (target.incidence.portEdge secondPort)).1‖
                      ‖(value.1 (target.incidence.portEdge firstPort)).2 -
                        (value.1 (target.incidence.portEdge secondPort)).2‖ ∨
                    epsilon ^ upsilon ≤ |value.2 F - value.2 G|) →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : ∀ part : TerminalComponent tree,
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let bound := epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native).toReal ≤ bound := by
  intro target
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, factory⟩ :=
    section14_actual_terminal_thirtyThree_supported_normal_and_gain tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d hd epsilon positive presentations schedule
  obtain ⟨source, sfinite, joint, contact, normal, gain⟩ := factory d hd epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_, ?_⟩
  · intro tau radius R nonnegativeRadius centers q measurableQ bounded support fixed inputs localQ native coefficient
    obtain ⟨test, measurableTest, testBound, testSupport, _transport, readback⟩ :=
      exists_supported_terminal_test tree d fixed inputs terminal tau centers radius R
        q measurableQ bounded support
    have result := normal tau test measurableTest 1 R nonnegativeRadius
      (fun state => (testBound state).2)
      (fun state nonzero => ⟨fun edge => ((testSupport state nonzero).2 edge).2,
        (testSupport state nonzero).1⟩)
      (terminalFixedParameters tree d fixed inputs terminal)
    have same : test =ᵐ[native] localQ := by
      filter_upwards [contact (terminalFixedParameters tree d fixed inputs terminal)] with state hstate
      exact readback state hstate.1
    have sameAbsolute : (fun state => ENNReal.ofReal |test state|) =ᵐ[native]
        (fun state => ENNReal.ofReal |localQ state|) :=
      same.fun_comp (fun value => ENNReal.ofReal |value|)
    refine ⟨result.1.congr same, ?_, ?_⟩
    · have original := result.2.1
      rw [lintegral_congr_ae sameAbsolute] at original
      simpa only [ENNReal.ofReal_one, mul_one] using original
    · have original := result.2.2
      rw [integral_congr_ae same] at original
      simpa only [ENNReal.ofReal_one, mul_one] using original
  · intro tau small upsilon hu Cv radius centers q measurableQ bounded support cases fixed inputs localQ native bound
    obtain ⟨test, measurableTest, testBound, testSupport, transport, readback⟩ :=
      exists_supported_terminal_test tree d fixed inputs terminal tau centers radius
        (|Real.log epsilon| ^ Cv) q measurableQ bounded support
    have testCases : target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
        ∀ state, test state ≠ 0 →
          epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                (state.1 (target.incidence.portEdge secondPort)).1‖
              ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 F - state.2 G| := by
      apply cases.imp_right
      intro event state nonzero
      have transferred := event _ (transport state nonzero).1
      dsimp only at transferred
      rwa [(transport state nonzero).2] at transferred
    have result := (gain tau small upsilon hu Cv test measurableTest 1 (by norm_num)
      (fun state => (testBound state).2)
      (fun state nonzero => ⟨fun edge => ((testSupport state nonzero).2 edge).2,
        (testSupport state nonzero).1⟩) testCases).2
        (terminalFixedParameters tree d fixed inputs terminal)
    have same : test =ᵐ[native] localQ := by
      filter_upwards [contact (terminalFixedParameters tree d fixed inputs terminal)] with state hstate
      exact readback state hstate.1
    have sameAbsolute : (fun state => ENNReal.ofReal |test state|) =ᵐ[native]
        (fun state => ENNReal.ofReal |localQ state|) := same.fun_comp (fun value => ENNReal.ofReal |value|)
    refine ⟨result.1.congr same, ?_, ?_⟩
    · have signed : |definition73AssociatedEpsilonFactor d target.incidence epsilon *
          ∫ state, test state ∂native| ≤ bound := by
        simpa only [one_mul] using result.2.1
      rwa [integral_congr_ae same] at signed
    · have absolute : definition73AssociatedEpsilonFactor d target.incidence epsilon *
          (∫⁻ state, ENNReal.ofReal |test state| ∂native).toReal ≤ bound := by
        simpa only [one_mul] using result.2.2
      rwa [lintegral_congr_ae sameAbsolute] at absolute
end
end Boltzmann.Molecule.Section14TerminalTest
