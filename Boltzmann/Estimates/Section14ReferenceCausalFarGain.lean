module

public import Boltzmann.Estimates.Section14TerminalCausalFarGain
public import Boltzmann.Estimates.Section14ReferenceFarGain

/-!
# The actual recorded far pair supplies its causal native gain envelope

The same original tally and pair determine the actual 33A terminal. The
original contact-supported far branch proves its actual native goodness,
then the SAME chosen fixed ports have the printed layer/phase/time event.
That event's explicit causal envelope dominates q and has a genuine native
integral gain at every boundary. All source choices precede q. Consumer:
the reserved far events in the reverse integral bound for (14.28)/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition Section14CausalNearEnvelope
open scoped ENNReal
noncomputable section

/-- Same actual far case, same selected native ports, pointwise causal
majorant and independently proved every-boundary native envelope gain. -/
theorem exists_reference_causal_far_gain
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : data.incidence.Port)
    (pair : Section14FirstPairWitness data.incidence (blocks index).steps first second)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree pair.firstAtom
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
            epsilon ≤ Real.exp (-1) →
            epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d target.layers.bounds.ellHi (tau.1 : ℝ) →
            ∀ (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
              (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
              Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
              (∀ state, q state ≠ 0 →
                (originalRead tree d terminal state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                  ∀ edge, ‖((originalRead tree d terminal state).1 edge).1 - centers edge‖ ≤ radius ∧
                    ‖((originalRead tree d terminal state).1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
              (∀ state, q state ≠ 0 → ∀ atom,
                state ∈ (original atom).definition73RegularContactStateSet epsilon) →
              (∀ state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
                (data.incidence.portEdge first) (data.incidence.portEdge second) 1) →
              (∀ state, |q state| ≤ Section14CausalFarEnvelope.envelope tree d terminal tau centers radius
                (|Real.log epsilon| ^ Cv) epsilon (initialLinkUpsilon d) F G firstPort secondPort state) ∧
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : ∀ part : TerminalComponent tree,
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence),
                let localQ := fun state => Section14CausalFarEnvelope.envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
                  epsilon (initialLinkUpsilon d) F G firstPort secondPort (reassemble tree d fixed inputs terminal state)
                let native := source (terminalFixedParameters tree d fixed inputs terminal)
                let bound := epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
                Integrable localQ native ∧
                  |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                    ∫ state, localQ state ∂native| ≤ bound ∧
                  ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                    (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree terminal target
  have inBlock : (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ (blocks index).steps := by
    exact (congrArg (fun steps => (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ steps)
      pair.record).mpr (List.mem_append_right _ List.mem_cons_self)
  have inTally : (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ T.steps := by
    rw [record, List.mem_flatten]
    exact ⟨(blocks index).steps, List.mem_ofFn.mpr ⟨index, rfl⟩, inBlock⟩
  have actual := section14_tally_pair_terminal data wf regular T start shapes pair.remaining
    {pair.firstAtom, pair.secondAtom} pair.firstAtom (Finset.mem_insert_self _ _) inTally pair.shape
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
      firstFixed, secondFixed, fixedDifferent, fixedShape, factory⟩ :=
    exists_terminal_causal_far_gain tree terminal actual.1 actual.2.1
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom, secondAtom,
    firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d dimension epsilon positive presentations schedule
  obtain ⟨source, sfinite, joint, contact, gain⟩ := factory d dimension epsilon positive presentations schedule
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau smallLog small Cv radius centers q _measurableQ bounded support contacts far
  have originalGood := section14_first_pair_far_good data.incidence wf.linePathWellFormed
    wf.parentAcyclic regular pair epsilon original (Function.support q) contacts far data.links data.layers
  have terminalGood := actual.2.2.2 d epsilon original (Function.support q) contacts originalGood
  let ctx : GoodnessContext d target.incidence :=
    ⟨epsilon, originalRead tree d terminal '' Function.support q, target.links, target.layers⟩
  let targetWf := terminalWellFormed tree terminal
  have separation := section14_good_pair_separation targetWf.linePathWellFormed targetWf.parentAcyclic
    actual.2.1 targetWf.atomsHaveTwoTopPorts targetWf.atomsHaveTwoBottomPorts ctx F G different exhaustive
    firstPort secondPort firstAtom secondAtom firstFixed secondFixed terminalGood
  refine ⟨?_, gain tau smallLog small Cv radius centers⟩
  apply Section14CausalFarEnvelope.le_envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
    epsilon (initialLinkUpsilon d) F G firstPort secondPort q (fun state => (bounded state).2) support
  intro state nonzero
  rcases separation with layers | event
  · exact Or.inl layers
  · apply Or.inr
    have member : state ∈ Function.support q := nonzero
    have selected := event (originalRead tree d terminal state) ⟨state, member, rfl⟩
    simpa only [ctx, nearThreshold, farThreshold, initialLinkFarFactor, Real.rpow_eq_pow, dist_eq_norm] using selected

end
end Boltzmann.Molecule.Section14TerminalTest
