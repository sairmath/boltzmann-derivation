module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordTransport

/-!
# Original incoming speed at the actual canonical prefix

The same free reader preserves the incoming phase pair through its whole
cut and component restriction. Genuine presentations may differ by a
simultaneous swap; the relative-velocity norm is unchanged. The actual
guarded build transports this fact and regular contact together, then the
same deletion trace reads the speed on the ORIGINAL source state.

Consumer: HUB's original speed product in the same canonical primitive.
The actual theta graph supplies regularity. No flux equality, frame
alignment, new kernel or numerical payment is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeed

open Classical Boltzmann.Molecule HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open ActualProfileCutTree.P818
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open Section92ActualWordCanonicalThreeFrameReadback

noncomputable section

private def incomingSpeed {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (phases : Definition73AllEdgePhaseConfiguration d M) : ℝ :=
  let pair := presentation.incomingPhasePair phases
  ‖pair.1.2 - pair.2.2‖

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

private theorem freeReader_incomingSpeed (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    incomingSpeed
        (ActualNativeFreeSpine.canonicalFamily
          (generalCutOutputData_wellFormed data wf selection true) atom)
        (ActualNativeKeptFreeReadback.freeReader data wf selection d state).1 =
      incomingSpeed
        (ActualNativeFreeSpine.canonicalFamily wf
          (outputAtomEmbedding data wf selection true atom)) state.1 := by
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection (ActualNativeFreeSpine.canonicalFamily wf)
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection true
  let child := ActualNativeFreeSpine.canonicalFamily
    (generalCutOutputData_wellFormed data wf selection true) atom
  let decoded := restriction.sourceAtomBranchPresentation child
  have pulled := restriction.sourceAtomBranchPresentation_incomingPhasePair child wholeState
  have aligned := incomingSpeed_eq_of_presentation restriction.sourceWellFormed.linePathWellFormed
    decoded (whole (restriction.atomEquiv.symm atom).val) wholeState.1
  have original := generalCutOriginalBranchPresentation_phasePairs wf.linePathWellFormed
    wf.parentAcyclic selection
    (ActualNativeFreeSpine.canonicalFamily wf (restriction.atomEquiv.symm atom).val)
    state.1
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection d
      (ActualNativeFreeSpine.canonicalFamily wf) epsilon state regular)
  change incomingSpeed child (restriction.pullbackAllEdgeRealAssociatedState wholeState).1 = _
  calc
    _ = incomingSpeed decoded wholeState.1 := by unfold incomingSpeed; rw [pulled]
    _ = incomingSpeed (whole (restriction.atomEquiv.symm atom).val) wholeState.1 := aligned
    _ = _ := congrArg (fun pair : PhasePoint d × PhasePoint d =>
      ‖pair.1.2 - pair.2.2‖) original.1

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

private theorem actual_prefix_incomingSpeed_target
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (ActualNativeFreeSpine.canonicalFamily
      (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n d state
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
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length →
      property (actualBuildPrefixFreeRemainder output leaf no33B index)
        (actualBuildPrefixState output leaf no33B index d state) := by
    intro index
    induction index with
    | zero =>
        intro _
        exact ⟨regular, fun _ => rfl⟩
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length := by
          rcases valid with zero | before
          · omega
          · exact before
        have inherited := previous (Or.inr (Nat.lt_of_succ_lt more))
        let R := actualBuildPrefixFreeRemainder output leaf no33B index
        let read := actualBuildPrefixState output leaf no33B index d state
        obtain ⟨node, next, _, _, readEq⟩ := actual_build_prefix_head output leaf no33B index more
        have peeled : property (R.peel node.selection)
            (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection d read) := by
          refine ⟨ActualRawTerminalFreeDescent.freeReader_regularContact R.data R.wf
            node.selection d epsilon read (ActualNativeFreeSpine.canonicalFamily R.wf)
            (ActualNativeFreeSpine.canonicalFamily (R.peel node.selection).wf) inherited.1, ?_⟩
          intro atom
          rw [FreeRemainder.peel_atom_apply]
          exact (freeReader_incomingSpeed R.data R.wf node.selection d epsilon read
            inherited.1 atom).trans
            (inherited.2 (outputAtomEmbedding R.data R.wf node.selection true atom))
        exact transport_prefix_facts property next (readEq d state) peeled
  exact prefixes n guard

/-- The actual canonical head reads the ORIGINAL incoming speed on the
same graph and state. The guard admits the root and every real remaining
prefix. Both branch orders are allowed; no ordered-pair equality is needed. -/
theorem actual_build_prefix_original_incoming_speed
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d theta, raw) ∈
      wordReadbackGraph output leaf no33B choices orientations input.presentations) :
    let trace := output.word.trace leaf.1
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n d (trace.stateTransport raw)
    ∀ site : R.data.incidence.Atom,
      let localPair := (ActualNativeFreeSpine.canonicalFamily R.wf site).incomingPhasePair read.1
      let originalPair := (input.presentations
        (trace.retainedAtomEmbedding (R.atom site))).incomingPhasePair raw.1
      ‖localPair.1.2 - localPair.2.2‖ = ‖originalPair.1.2 - originalPair.2.2‖ := by
  intro trace R read site
  have regular := graph.1
  have targetRegular := regular_stateTransport trace input.presentations
    (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed) epsilon raw regular
  have prefixFacts := actual_prefix_incomingSpeed_target output leaf no33B
    (trace.stateTransport raw) targetRegular n guard
  exact (prefixFacts.2 site).trans
    (trace_incomingSpeed trace input.presentations
      (ActualNativeFreeSpine.canonicalFamily trace.target_wellFormed) epsilon raw regular
      (R.atom site))

/-- The actual canonical prefix reads the same target incoming speed, retaining
its regular-contact qualification and the actual root-or-prefix guard. -/
theorem actual_build_prefix_target_incoming_speed
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈ (ActualNativeFreeSpine.canonicalFamily
      (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon)
    (n : ℕ) (guard : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n d state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      ∀ atom, incomingSpeed (ActualNativeFreeSpine.canonicalFamily R.wf atom) read.1 =
        incomingSpeed (ActualNativeFreeSpine.canonicalFamily
          (output.word.trace leaf.1).target_wellFormed (R.atom atom)) state.1 :=
  actual_prefix_incomingSpeed_target output leaf no33B state regular n guard



/-- The actual free reader preserves the canonical incoming relative-velocity norm. -/
theorem actual_free_reader_incoming_relative_norm
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    let pair := (ActualNativeFreeSpine.canonicalFamily
      (generalCutOutputData_wellFormed data wf selection true) atom).incomingPhasePair
      (ActualNativeKeptFreeReadback.freeReader data wf selection d state).1
    let original := (ActualNativeFreeSpine.canonicalFamily wf
      (outputAtomEmbedding data wf selection true atom)).incomingPhasePair state.1
    ‖pair.1.2 - pair.2.2‖ = ‖original.1.2 - original.2.2‖ := by
  exact freeReader_incomingSpeed data wf selection d epsilon state regular atom
end
end Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeed
