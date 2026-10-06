module

public import Boltzmann.Estimates.Section14OriginalThirtyThreeFarWord
public import Boltzmann.Estimates.Section14ReferenceCausalFarGain

/-!
# A recorded original far case supplies the SAME word's chosen far mask

The original tally locates its actual regular33A terminal. For ANY genuine
fixed pair already chosen by the actual native word, the actual far-case
contact transport gives that pair's printed phase/layer/time event. No
second source or fixed-port choice is introduced. The mask is one on the
original test support. Consumer: recorded far branches of14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition Section14CausalNearEnvelope
noncomputable section

private theorem on_support_one {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (terminal : TerminalComponent tree)
    (tau : PositiveLayerWidth) (centers : (terminalData tree terminal).incidence.Edge → Position d)
    (radius speed epsilon upsilon : ℝ) (F G : (terminalData tree terminal).incidence.Atom)
    (firstPort secondPort : (terminalData tree terminal).incidence.Port)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (lower : ∀ state, |q state| ≤ Section14CausalFarEnvelope.envelope tree d terminal tau centers radius speed
      epsilon upsilon F G firstPort secondPort state)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) (nonzero : q state ≠ 0) :
    Section14CausalFarEnvelope.envelope tree d terminal tau centers radius speed epsilon upsilon
      F G firstPort secondPort state = 1 := by
  have bound := lower state
  unfold Section14CausalFarEnvelope.envelope at bound ⊢
  split_ifs at bound ⊢
  · rfl
  · exact False.elim (nonzero (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _))))

/-- The recorded original far case supplies the causal mask for any SAME
previously chosen actual33A word pair, without choosing another source. -/
theorem reference_far_word_selector
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (index : Fin n) (first second : data.incidence.Port)
    (pair : Section14FirstPairWitness data.incidence (blocks index).steps first second) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    let terminal := terminalOfOriginalAtom tree pair.firstAtom
    let target := terminalData tree terminal
    target.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧ target.incidence.IsRegular ∧
      ∀ (F G : target.incidence.Atom), F ≠ G →
        (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) →
        ∀ (firstPort secondPort : target.incidence.Port),
          target.incidence.portAtom firstPort = F → target.incidence.portAtom secondPort = G →
          target.incidence.edgeForm (target.incidence.portEdge firstPort) = .nonemptyEnd .fixed →
          target.incidence.edgeForm (target.incidence.portEdge secondPort) = .nonemptyEnd .fixed →
        ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
          (tau : PositiveLayerWidth) (Cv radius : ℝ) (centers : target.incidence.Edge → Position d)
          (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
          (∀ state, |q state| ≤ 1) →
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
          ∀ state, q state ≠ 0 → Section14CausalFarEnvelope.envelope tree d terminal tau centers radius
            (|Real.log epsilon| ^ Cv) epsilon (initialLinkUpsilon d) F G firstPort secondPort state = 1 := by
  intro tree terminal target
  have inBlock : (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ (blocks index).steps :=
    (congrArg (fun steps => (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ steps)
      pair.record).mpr (List.mem_append_right _ List.mem_cons_self)
  have inTally : (pair.remaining, {pair.firstAtom, pair.secondAtom}) ∈ T.steps := by
    rw [record, List.mem_flatten]
    exact ⟨(blocks index).steps, List.mem_ofFn.mpr ⟨index, rfl⟩, inBlock⟩
  have actual := section14_tally_pair_terminal data wf regular T start shapes pair.remaining
    {pair.firstAtom, pair.secondAtom} pair.firstAtom (Finset.mem_insert_self _ _) inTally pair.shape
  refine ⟨actual.1, actual.2.1, ?_⟩
  intro F G different exhaustive firstPort secondPort firstAtom secondAtom firstFixed secondFixed
    d epsilon original tau Cv radius centers q bounded support contacts far
  have originalGood := section14_first_pair_far_good data.incidence wf.linePathWellFormed
    wf.parentAcyclic regular pair epsilon original (Function.support q) contacts far data.links data.layers
  have terminalGood := actual.2.2.2 d epsilon original (Function.support q) contacts originalGood
  let ctx : GoodnessContext d target.incidence :=
    ⟨epsilon, originalRead tree d terminal '' Function.support q, target.links, target.layers⟩
  let targetWf := terminalWellFormed tree terminal
  have separation := section14_good_pair_separation targetWf.linePathWellFormed targetWf.parentAcyclic
    actual.2.1 targetWf.atomsHaveTwoTopPorts targetWf.atomsHaveTwoBottomPorts ctx F G different exhaustive
    firstPort secondPort firstAtom secondAtom firstFixed secondFixed terminalGood
  have majorant : ∀ state, |q state| ≤ Section14CausalFarEnvelope.envelope tree d terminal tau centers radius
      (|Real.log epsilon| ^ Cv) epsilon (initialLinkUpsilon d) F G firstPort secondPort state := by
    apply Section14CausalFarEnvelope.le_envelope tree d terminal tau centers radius (|Real.log epsilon| ^ Cv)
      epsilon (initialLinkUpsilon d) F G firstPort secondPort q bounded support
    intro state nonzero
    rcases separation with layers | event
    · exact Or.inl layers
    · apply Or.inr
      have selected := event (originalRead tree d terminal state) ⟨state, nonzero, rfl⟩
      simpa only [ctx, nearThreshold, farThreshold, initialLinkFarFactor, Real.rpow_eq_pow, dist_eq_norm] using selected
  exact ⟨majorant, on_support_one tree d terminal tau centers radius (|Real.log epsilon| ^ Cv) epsilon
    (initialLinkUpsilon d) F G firstPort secondPort q majorant⟩

end
end Boltzmann.Molecule.Section14TerminalTest
