module

public import Boltzmann.Molecule.Section14GoodPairSeparation
public import Boltzmann.Molecule.OriginalNonserialCCNativeWeight
public import Boltzmann.Estimates.Section14TerminalThirtyThreeTestGain

/-!
# A good actual 33A terminal gives the original input its paper epsilon gain

Definition 9.4 goodness on the actual terminal image supplies the native
factory's event for its own fixed ports. The existing same-input estimate
then applies with the paper's exact upsilon. The kernel is chosen before
all tests and boundaries; its joint law and every-input readback remain.
This consumes terminal goodness, not an assumed analytic estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality
open scoped ENNReal
noncomputable section

/-- The same original observable obtains the genuine native 33A gain from
Definition 9.4 goodness of its actual terminal image, at every causal boundary. -/
theorem exists_good_terminal_thirtyThree_gain
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : (terminalData tree terminal).incidence.IsRegular)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (schedule : (terminalData tree terminal).incidence.Definition73AtomLinearization) :
    let target := terminalData tree terminal
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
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
          (GoodnessContext.mk epsilon (read '' Function.support q) target.links target.layers).IsGoodThirtyThreeA
            ((CutComponent.remainderOf target.incidence Finset.univ).piece Finset.univ) →
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => q (reassemble tree d fixed inputs terminal state)
            let native := source (terminalFixedParameters tree d fixed inputs terminal)
            let bound := epsilon ^ initialLinkUpsilon d *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)
            Integrable localQ native ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, localQ state ∂native| ≤ bound ∧
              definition73AssociatedEpsilonFactor d target.incidence epsilon *
                (∫⁻ state, ENNReal.ofReal |localQ state| ∂native).toReal ≤ bound := by
  intro target read
  obtain ⟨F, G, first, second, different, exhaustive, ownerFirst, ownerSecond,
      fixedFirst, fixedSecond, _, _, factory⟩ :=
    exists_terminal_thirtyThree_test_gain tree terminal shape regular
  obtain ⟨source, sfinite, joint, contact, gain⟩ := factory d dimension epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau small Cv radius centers q measurableQ bounded support good fixed inputs
  have range := OriginalNonserialCCNativeWeight.paper_upsilon_range (d := d) (by omega)
  have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dimension
  have exponent : 0 < initialLinkUpsilon d ∧ initialLinkUpsilon d < 1 / 3 :=
    ⟨range.1, range.2.trans_le (one_div_le_one_div_of_le (by norm_num) (by nlinarith))⟩
  let ctx : GoodnessContext d target.incidence :=
    ⟨epsilon, read '' Function.support q, target.links, target.layers⟩
  let targetWf := terminalWellFormed tree terminal
  have separation := section14_good_pair_separation targetWf.linePathWellFormed targetWf.parentAcyclic
    regular targetWf.atomsHaveTwoTopPorts targetWf.atomsHaveTwoBottomPorts ctx F G different exhaustive
      first second ownerFirst ownerSecond fixedFirst fixedSecond good
  apply gain tau small (initialLinkUpsilon d) exponent Cv radius centers q measurableQ bounded support
    (separation.imp_right ?_) fixed inputs
  intro event state nonzero
  have selected := event (read state) ⟨state, nonzero, rfl⟩
  simpa only [ctx, read, nearThreshold, farThreshold, initialLinkFarFactor, Real.rpow_eq_pow, dist_eq_norm] using selected

end
end Boltzmann.Molecule.Section14TerminalTest
