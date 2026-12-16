module

public import Boltzmann.Estimates.Section14ActualFreeTerminalGoodPair
public import Boltzmann.Estimates.Section14GoodThirtyThreeTestGain

/-!
# The selected original good 33A piece gives the actual same-input gain

The original selected piece supplies the actual free shape and its
atom-bearing terminal shape before any test is chosen. Its original
Definition 9.4 witnesses then reach that literal terminal through the
proved cut and component readers. The existing local native factory gives
the SAME original reassembled observable its paper epsilon gain.
This retains the actual fixed continuation and causal boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality
open ComponentRestrictionConstruction GeneralCutOutputRegular
open MoleculeData.GeneralCutComponents
open scoped ENNReal
noncomputable section

private theorem selected_geometry
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A)
    (component : (generalCutOutputData data wf A true).incidence.MoleculeComponent) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    let target := componentRestrictionData free freeWf {component}
    Nonempty target.incidence.Atom →
      target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧ target.incidence.IsRegular := by
  intro free freeWf target nonempty
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have allAtoms := q1217_actual_component_allowed_all_atoms R (Or.inr (Or.inr (Or.inr freeShape))) nonempty
  exact ⟨q1217_actual_component_thirtyThreeA R freeRegular allAtoms freeShape,
    isRegular_of_componentRestriction R freeRegular⟩

/-- Original selected good-pair witnesses produce the actual terminal's
same-observable epsilon gain, with its kernel chosen before the observable. -/
theorem exists_selected_good_pair_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A)
    (fixed : CutTree (generalCutOutputData data wf A false)
      (generalCutOutputData_wellFormed data wf A false))
    (component : (generalCutOutputData data wf A true).incidence.MoleculeComponent)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    let tree := CutTree.cut A (.leaf free freeWf) fixed
    let target := terminalData tree (Sum.inl component)
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) (Sum.inl component)
    Nonempty target.incidence.Atom →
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
          ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) ∧
      ∀ (tau : PositiveLayerWidth),
        epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d target.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
          (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
          Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
          (∀ state, q state ≠ 0 →
            (read state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              ∀ edge, ‖((read state).1 edge).1 - centers edge‖ ≤ radius ∧
                ‖((read state).1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
          (∀ state, q state ≠ 0 → ∀ atom,
            state ∈ (original atom).definition73RegularContactStateSet epsilon) →
          (GoodnessContext.mk epsilon (Function.support q) data.links data.layers).IsGoodThirtyThreeA
            ((CutComponent.remainderOf data.incidence Finset.univ).piece A) →
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => q (reassemble tree d fixed inputs (Sum.inl component) state)
            let native := source (terminalFixedParameters tree d fixed inputs (Sum.inl component))
            let bound := epsilon ^ initialLinkUpsilon d *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)
            Integrable localQ native ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, localQ state ∂native| ≤ bound ∧
              definition73AssociatedEpsilonFactor d target.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |localQ state| ∂native).toReal ≤ bound := by
  intro free freeWf tree target read nonempty presentations schedule
  obtain ⟨targetShape, targetRegular⟩ := selected_geometry data wf regular A shape component nonempty
  obtain ⟨source, sfinite, joint, contact, gain⟩ := exists_good_terminal_thirtyThree_gain tree
    (Sum.inl component) targetShape targetRegular d dimension epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau small Cv radius centers q measurableQ bounded support contacts good boundary inputs
  have terminalGood : (GoodnessContext.mk epsilon (read '' Function.support q) target.links target.layers).IsGoodThirtyThreeA
      ((CutComponent.remainderOf target.incidence Finset.univ).piece Finset.univ) :=
    section14_actual_free_terminal_good_thirtyThreeA data wf regular A fixed component
      epsilon original (Function.support q) contacts nonempty good
  with_reducible exact gain tau small Cv radius centers q measurableQ bounded support terminalGood boundary inputs

end
end Boltzmann.Molecule.Section14TerminalTest
