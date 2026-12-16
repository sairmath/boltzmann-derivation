module

public import Boltzmann.Molecule.Section14TerminalPortPhase
public import Boltzmann.Estimates.Section14TerminalThirtyThreeTestGain

/-!
# Original Section 14 far witnesses give the actual terminal 33A gain

The original subcase's contact equations, original port variables and
signed clocks supply the native geometric/time event. Thus the local
33A estimate is applied to the same reassembled original observable at
the actual causal boundary. Only Section 14's far/time alternatives are
used; no layer-changing generalization or ancestor law is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition
open Section14TerminalWitnessReadback
open scoped ENNReal
noncomputable section

/-- The original contact-supported far/time conditions produce the SAME
original observable's native 33A gain at its inherited fixed parameters. -/
theorem exists_terminal_thirtyThree_original_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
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
              (∀ state, q state ≠ 0 → ∀ atom,
                state ∈ (original atom).definition73RegularContactStateSet epsilon) →
              (∀ state, q state ≠ 0 →
                epsilon ^ (1 - upsilon) ≤
                  max ‖(state.1 (data.incidence.portEdge (originalPort tree terminal firstPort))).1 -
                      (state.1 (data.incidence.portEdge (originalPort tree terminal secondPort))).1‖
                    ‖(state.1 (data.incidence.portEdge (originalPort tree terminal firstPort))).2 -
                      (state.1 (data.incidence.portEdge (originalPort tree terminal secondPort))).2‖ ∨
                  epsilon ^ upsilon ≤
                    |state.2 (terminalAtomSigmaEquiv tree ⟨terminal, F⟩) -
                      state.2 (terminalAtomSigmaEquiv tree ⟨terminal, G⟩)|) →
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
    exists_terminal_thirtyThree_test_gain tree terminal shape regular
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d hd epsilon positive presentations schedule
  obtain ⟨source, sfinite, joint, contact, gain⟩ := factory d hd epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau small upsilon hu Cv radius centers q measurableQ bounded support contacts event fixed inputs
  apply gain tau small upsilon hu Cv radius centers q measurableQ bounded support (Or.inr ?_) fixed inputs
  intro state nonzero
  have glue : definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1) = state.1 := by
    exact congrArg Subtype.val
      ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)).apply_symm_apply
          ⟨state.1, fun _ => rfl⟩)
  have originalContact : ∀ atom,
      (definition73GlueFixedPhase d data.incidence
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1), state.2) ∈
          (original atom).definition73RegularContactStateSet epsilon := by
    simpa only [glue] using contacts state nonzero
  have first := terminal_port_phase tree d original epsilon
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2) originalContact terminal firstPort
  have second := terminal_port_phase tree d original epsilon
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2) originalContact terminal secondPort
  rw [glue] at first second
  dsimp only
  rw [first, second, terminal_clock, terminal_clock]
  exact event state nonzero

end
end Boltzmann.Molecule.Section14TerminalTest
