module

public import Boltzmann.Estimates.Section14TallyPairTerminal
public import Boltzmann.Estimates.Section14GoodThirtyThreeTestGain
public import Boltzmann.Molecule.Section14FirstPairWitness

/-!
# The original far reference branch gives the SAME input's actual pair gain

The retained pair witness locates its exact original row in the complete
tally and produces its actual 33A terminal. Original contact and the far
branch give the same pair's goodness, transported to that terminal's exact
image support. The existing native factory supplies the SAME q gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition
open scoped ENNReal
noncomputable section

/-- The recorded original far pair constructs the actual native source
and its paper epsilon gain at every actual causal boundary. -/
theorem exists_reference_far_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : data.incidence.Port)
    (pair : Section14FirstPairWitness data.incidence (blocks index).steps first second)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ) (positive : 0 < epsilon)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree pair.firstAtom
    let target := terminalData tree terminal
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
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
          (∀ state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first) (data.incidence.portEdge second) 1) →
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
  intro tree terminal target read presentations schedule
  have inBlock : (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ (blocks index).steps := by
    exact (congrArg (fun steps => (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ steps)
      pair.record).mpr (List.mem_append_right _ List.mem_cons_self)
  have inTally : (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ T.steps := by
    rw [record, List.mem_flatten]
    exact ⟨(blocks index).steps, List.mem_ofFn.mpr ⟨index, rfl⟩, inBlock⟩
  have actual := section14_tally_pair_terminal data wf regular T start shapes pair.remaining
    {pair.firstAtom, pair.secondAtom} pair.firstAtom (Finset.mem_insert_self _ _) inTally pair.shape
  obtain ⟨source, sfinite, joint, contact, gain⟩ := exists_good_terminal_thirtyThree_gain tree
    terminal actual.1 actual.2.1 d dimension epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau small Cv radius centers q measurableQ bounded support contacts far boundary inputs
  have originalGood := section14_first_pair_far_good data.incidence wf.linePathWellFormed
    wf.parentAcyclic regular pair epsilon original (Function.support q) contacts far data.links data.layers
  have terminalGood := actual.2.2.2 d epsilon original (Function.support q) contacts originalGood
  with_reducible exact gain tau small Cv radius centers q measurableQ bounded support terminalGood boundary inputs

end
end Boltzmann.Molecule.Section14TerminalTest
