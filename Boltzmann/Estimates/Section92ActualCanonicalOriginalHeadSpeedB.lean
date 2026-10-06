module

public import Boltzmann.Estimates.Section92ActualWordBuildPrefixB
public import Boltzmann.Estimates.Section92ActualWordReadbackB
public import Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeed
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTransport
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Original incoming speed at the actual extended canonical prefix

`Section92ActualCanonicalOriginalHeadSpeed`, for words whose leaves may carry
`{33B}` components. The same free reader preserves the incoming phase pair
through its whole cut and component restriction; genuine presentations may
differ by a simultaneous swap, and the relative-velocity norm is unchanged.
Every step of the actual extended build (`Section92ActualWordBuildPrefixB`),
a `{33B}` node included, reads the next state by the literal free reader of
its own cut (`actual_build_prefix_headB`), so the guarded walk transports
this fact and regular contact together, then the same deletion trace reads
the speed on the ORIGINAL source state. The fixed `{33B}` leaf is never read
here: only atoms of the current free remainder are.

Consumer: HUB's original speed product in the same canonical primitive on
the extended co-spine. The actual theta graph `wordReadbackGraphB` supplies
regularity. No flux equality, frame alignment, new kernel, numerical payment
or `NoThirtyThreeB` is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeedB

open Classical Boltzmann.Molecule HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB OrientationsB AnglesB)
open ActualProfileCutTree.P818
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open Section92ActualWordBuildPrefixB Section92ActualWordReadbackB
open Section92ActualCanonicalOriginalHeadSpeed

noncomputable section

-- copy of the private incomingSpeed in Section92ActualCanonicalOriginalHeadSpeed
private def incomingSpeed {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) : ℝ :=
  let pair := presentation.incomingPhasePair phases
  ‖pair.1.2 - pair.2.2‖

-- copy of the private incomingSpeed_eq_of_presentation in
-- Section92ActualCanonicalOriginalHeadSpeed
private theorem incomingSpeed_eq_of_presentation {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) :
    incomingSpeed first phases = incomingSpeed second phases := by
  unfold incomingSpeed
  rcases direct_or_simultaneouslySwapped hpath first second with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct phases]
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped phases]
    exact norm_sub_rev _ _

-- copy of the private deletion_incomingSpeed in Section92ActualCanonicalOriginalHeadSpeed
private theorem deletion_incomingSpeed {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (atom : target.incidence.Atom)
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    incomingSpeed presentation (deletion.definition73RealAssociatedStateTransport state).1 =
      incomingSpeed (presentations (deletion.atomEquiv.symm atom).val) state.1 := by
  have portReader (port : target.incidence.Port) :
      deletion.upperRepresentativePhaseTransport state.1 (target.incidence.portEdge port) =
        state.1 (source.incidence.portEdge (deletion.portEquiv.symm port).val) := by
    have edgeMap := deletion.portEdge_map (deletion.portEquiv.symm port)
    simp only [Equiv.apply_symm_apply] at edgeMap
    rw [edgeMap]
    exact deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
      presentations epsilon state regular _
  let pulled := deletion.pullbackDefinition73AtomBranchPresentation presentation
  have incoming : presentation.incomingPhasePair
      (deletion.upperRepresentativePhaseTransport state.1) = pulled.incomingPhasePair state.1 :=
    Prod.ext (portReader presentation.bottomFirst) (portReader presentation.bottomSecond)
  change incomingSpeed presentation (deletion.upperRepresentativePhaseTransport state.1) = _
  unfold incomingSpeed
  rw [incoming]
  exact incomingSpeed_eq_of_presentation deletion.sourceWellFormed.linePathWellFormed
    pulled (presentations (deletion.atomEquiv.symm atom).val) state.1

-- copy of the private trace_incomingSpeed in Section92ActualCanonicalOriginalHeadSpeed
private theorem trace_incomingSpeed {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target) :
    ∀ (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
      (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
      (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence),
      (∀ atom, state ∈ (sourcePresentations atom).definition73RegularContactStateSet epsilon) →
      ∀ atom : target.incidence.Atom,
        incomingSpeed (targetPresentations atom) (trace.stateTransport state).1 =
          incomingSpeed (sourcePresentations (trace.retainedAtomEmbedding atom)) state.1 := by
  induction trace with
  | done data wf =>
      intro sourcePresentations targetPresentations epsilon state _ atom
      exact incomingSpeed_eq_of_presentation wf.linePathWellFormed _ _ state.1
  | step first rest previous =>
      intro sourcePresentations targetPresentations epsilon state regular atom
      let middle := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have middleRegular := first.all_mem_regularContactStateSet_upperRepresentativePhaseTransport
        sourcePresentations middle epsilon state regular
      exact (previous middle targetPresentations epsilon
          (first.definition73RealAssociatedStateTransport state) middleRegular atom).trans
        (deletion_incomingSpeed first sourcePresentations epsilon state regular
          (rest.retainedAtomEmbedding atom) (middle _))

-- copy of the private transport_prefix_facts in Section92ActualCanonicalOriginalHeadSpeed
private theorem transport_prefix_facts {target : MoleculeData} {d : ℕ}
    (property : (R : FreeRemainder target) →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence → Prop)
    {first second : FreeRemainder target}
    {firstState : Definition73AllEdgeRealAssociatedVariables d first.data.incidence}
    {secondState : Definition73AllEdgeRealAssociatedVariables d second.data.incidence}
    (sameRemainder : first = second) (sameState : HEq firstState secondState)
    (facts : property second secondState) : property first firstState := by
  cases sameRemainder
  have same := eq_of_heq sameState
  exact same.symm ▸ facts

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

private theorem actual_prefix_incomingSpeed_targetB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (ActualNativeFreeSpine.canonicalFamily
      (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlanB select (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n d state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      ∀ atom, incomingSpeed (ActualNativeFreeSpine.canonicalFamily R.wf atom) read.1 =
        incomingSpeed (ActualNativeFreeSpine.canonicalFamily
          (output.word.trace leaf.1).target_wellFormed (R.atom atom)) state.1 := by
  let target := output.word.target leaf.1
  let property : (R : FreeRemainder target) →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence → Prop := fun R read =>
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      ∀ atom, incomingSpeed (ActualNativeFreeSpine.canonicalFamily R.wf atom) read.1 =
        incomingSpeed (ActualNativeFreeSpine.canonicalFamily
          (output.word.trace leaf.1).target_wellFormed (R.atom atom)) state.1
  have prefixes : ∀ index, index = 0 ∨ index <
      (refinePlanB select (outputMolecule output.word leaf)).length →
      property (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
        (actualBuildPrefixStateB output leaf select noTwo index d state) := by
    intro index
    induction index with
    | zero =>
        intro _
        exact ⟨regular, fun _ => rfl⟩
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlanB select (outputMolecule output.word leaf)).length := by
          rcases valid with zero | before
          · omega
          · exact before
        have inherited := previous (Or.inr (Nat.lt_of_succ_lt more))
        let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
        let read := actualBuildPrefixStateB output leaf select noTwo index d state
        obtain ⟨node, next, _, _, readEq⟩ :=
          actual_build_prefix_headB output leaf select noTwo index more
        have peeled : property (R.peel node.selection)
            (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection d read) := by
          refine ⟨ActualRawTerminalFreeDescent.freeReader_regularContact R.data R.wf
            node.selection d epsilon read (ActualNativeFreeSpine.canonicalFamily R.wf)
            (ActualNativeFreeSpine.canonicalFamily (R.peel node.selection).wf) inherited.1, ?_⟩
          intro atom
          rw [FreeRemainder.peel_atom_apply]
          exact (actual_free_reader_incoming_relative_norm R.data R.wf node.selection d epsilon
            read inherited.1 atom).trans
            (inherited.2 (outputAtomEmbedding R.data R.wf node.selection true atom))
        exact transport_prefix_facts property next (readEq d state) peeled
  exact prefixes n guard

/-- The actual extended canonical head reads the ORIGINAL incoming speed on
the same graph and state. The guard admits the root and every real remaining
prefix of the extended plan. Both branch orders are allowed; no ordered-pair
equality is needed. -/
theorem actual_build_prefix_original_incoming_speedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlanB select (outputMolecule output.word leaf)).length)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, raw) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations) :
    let trace := output.word.trace leaf.1
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n d (trace.stateTransport raw)
    ∀ site : R.data.incidence.Atom,
      let localPair := (ActualNativeFreeSpine.canonicalFamily R.wf site).incomingPhasePair read.1
      let originalPair := (input.presentations
        (trace.retainedAtomEmbedding (R.atom site))).incomingPhasePair raw.1
      ‖localPair.1.2 - localPair.2.2‖ = ‖originalPair.1.2 - originalPair.2.2‖ := by
  intro trace R read site
  have regular := graph.1
  have targetRegular := regular_stateTransport trace input.presentations
    (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed) epsilon raw regular
  have prefixFacts := actual_prefix_incomingSpeed_targetB output leaf select noTwo
    (trace.stateTransport raw) targetRegular n guard
  exact (prefixFacts.2 site).trans
    (trace_incomingSpeed trace input.presentations
      (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed) epsilon raw regular
      (R.atom site))

/-- The actual extended canonical prefix reads the same target incoming
speed, retaining its regular-contact qualification and the actual
root-or-prefix guard. -/
theorem actual_build_prefix_target_incoming_speedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (ActualNativeFreeSpine.canonicalFamily
      (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlanB select (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n d state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      ∀ atom, incomingSpeed (ActualNativeFreeSpine.canonicalFamily R.wf atom) read.1 =
        incomingSpeed (ActualNativeFreeSpine.canonicalFamily
          (output.word.trace leaf.1).target_wellFormed (R.atom atom)) state.1 :=
  actual_prefix_incomingSpeed_targetB output leaf select noTwo state regular n guard

end
end Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeedB
