module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordSelect

/-!
# Original unpaid atoms of the actual kept prefix head

Selected sites are read through the literal free outputs of the actual
refined build. A surviving atom is selected at the root exactly when it
is selected in the current continuation. At a kept head all selected
atoms lie on the free side, so every fixed atom belongs to the original
unpaid speed complement. This includes Two, unselected Three and isolated
heads without assuming an exclusion or choosing another node.

Consumer: HUB's remaining-speed Gaussian payment on this same actual head.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalPrefixUnpaidSpeedAtoms

open Classical Boltzmann.Molecule HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MoleculeData.GeneralCutComponents ActualProfileCutTree ActualProfileCutTree.P818
open Section92ActualWordCanonicalThreeFrameReadback

noncomputable section

-- Every actual constructor reads surviving selected atoms through the
-- same free decoder. A selected head site cannot survive its own erase.
private theorem actual_node_selected_free_iff {target : MoleculeData}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf)
    (nodeCases : ActualPrefixNodeCases R.data R.wf node)
    (free : CutTree (generalCutOutputData R.data R.wf node.selection true)
      (generalCutOutputData_wellFormed R.data R.wf node.selection true))
    (next : CoSpine free)
    (atom : (generalCutOutputData R.data R.wf node.selection true).incidence.Atom) :
    outputAtomEmbedding R.data R.wf node.selection true atom ∈
        selectedAtoms (node.node free next) ↔ atom ∈ selectedAtoms next := by
  rcases nodeCases with kept | selectedO | selectedC
  · rcases kept with ⟨selection, step, rfl⟩
    change outputAtomEmbedding R.data R.wf selection true atom ∈
      (selectedAtoms next).map (outputAtomEmbedding R.data R.wf selection true) ↔ _
    exact Finset.mem_map' _
  · rcases selectedO with ⟨other, deletion, shape, rfl⟩
    have different := (Finset.mem_erase.mp
      (FreeRemainder.outputAtom_mem R (Finset.univ.erase deletion.site.atom) atom)).1
    change outputAtomEmbedding R.data R.wf (Finset.univ.erase deletion.site.atom) true atom ∈
      insert deletion.site.atom ((selectedAtoms next).map
        (outputAtomEmbedding R.data R.wf (Finset.univ.erase deletion.site.atom) true)) ↔ _
    simp only [Finset.mem_insert, different, false_or, Finset.mem_map']
  · rcases selectedC with ⟨site, kind, shape, rfl⟩
    have different := (Finset.mem_erase.mp
      (FreeRemainder.outputAtom_mem R (Finset.univ.erase site) atom)).1
    change outputAtomEmbedding R.data R.wf (Finset.univ.erase site) true atom ∈
      insert site ((selectedAtoms next).map
        (outputAtomEmbedding R.data R.wf (Finset.univ.erase site) true)) ↔ _
    simp only [Finset.mem_insert, different, false_or, Finset.mem_map']

private theorem transport_prefix_selected {target : MoleculeData}
    (property : (R : FreeRemainder target) → CoSpineOn R.data R.wf → Prop)
    {first second : FreeRemainder target} (same : first = second)
    (spine : CoSpineOn first.data first.wf)
    (facts : property second
      (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) same) spine)) :
    property first spine := by
  cases same
  exact facts

variable {d : ℕ} {epsilon : ℝ} {source : InitialGainMolecule}
  {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d epsilon}

private theorem actual_prefix_selected_readback
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (guard : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    ∀ atom : R.data.incidence.Atom,
      R.atom atom ∈ selectedAtoms (wordSpine output leaf no33B).2 ↔
        atom ∈ selectedAtoms (actualBuildPrefixSpine output leaf no33B n).2 := by
  let target := output.word.target leaf.1
  let property : (R : FreeRemainder target) → CoSpineOn R.data R.wf → Prop :=
    fun R spine => ∀ atom, R.atom atom ∈ selectedAtoms (wordSpine output leaf no33B).2 ↔
      atom ∈ selectedAtoms spine.2
  have prefixes : ∀ index, index = 0 ∨ index <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length →
      property (actualBuildPrefixFreeRemainder output leaf no33B index)
        (actualBuildPrefixSpine output leaf no33B index) := by
    intro index
    induction index with
    | zero =>
        intro _
        exact fun _ => Iff.rfl
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length := by
          rcases valid with zero | before
          · omega
          · exact before
        have inherited := previous (Or.inr (Nat.lt_of_succ_lt more))
        let R := actualBuildPrefixFreeRemainder output leaf no33B index
        obtain ⟨node, remainderEq, nodeCases, spineEq, _⟩ :=
          actual_build_prefix_head output leaf no33B index more
        let next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) remainderEq)
            (actualBuildPrefixSpine output leaf no33B (index + 1))
        have peeled : property (R.peel node.selection) next := by
          intro atom
          rw [FreeRemainder.peel_atom_apply]
          have current := inherited (outputAtomEmbedding R.data R.wf node.selection true atom)
          rw [spineEq] at current
          exact current.trans (actual_node_selected_free_iff R node nodeCases next.1 next.2 atom)
        exact transport_prefix_selected property remainderEq
          (actualBuildPrefixSpine output leaf no33B (index + 1)) peeled
  exact prefixes n guard

/-- The same actual head packet, with original unpaid-speed qualification
for every fixed atom whenever its literal node is kept. The caller supplies
neither a node witness nor a selected-exclusion premise. -/
theorem actual_build_prefix_head_unpaid_speed_atoms
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (more : n + 1 <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    ∃ node : PeelNode R.data R.wf,
      ∃ remainderEq : actualBuildPrefixFreeRemainder output leaf no33B (n + 1) =
          R.peel node.selection,
        let next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
              CoSpineOn R.data R.wf) remainderEq)
            (actualBuildPrefixSpine output leaf no33B (n + 1))
        ActualPrefixNodeCases R.data R.wf node ∧
          actualBuildPrefixSpine output leaf no33B n =
            ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ ∧
          (∀ dimension
            (state : Definition73AllEdgeRealAssociatedVariables dimension
              (output.word.target leaf.1).incidence),
            HEq (actualBuildPrefixState output leaf no33B (n + 1) dimension state)
              (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection dimension
                (actualBuildPrefixState output leaf no33B n dimension state))) ∧
          ∀ (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection),
            node = PeelNode.ofKept selection step →
            ∀ atom : R.data.incidence.Atom, atom ∉ selection →
              (output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom) ∈
                Finset.univ \ sourceSelectedAtoms output leaf no33B := by
  let R := actualBuildPrefixFreeRemainder output leaf no33B n
  obtain ⟨node, remainderEq, nodeCases, spineEq, readEq⟩ :=
    actual_build_prefix_head output leaf no33B n more
  refine ⟨node, remainderEq, nodeCases, spineEq, readEq, ?_⟩
  intro selection step kept atom fixed
  have readback := actual_prefix_selected_readback output leaf no33B n
    (Or.inr (Nat.lt_of_succ_lt more)) atom
  have unselected : atom ∉ selectedAtoms (actualBuildPrefixSpine output leaf no33B n).2 := by
    cases kept
    rw [spineEq]
    change atom ∉ (selectedAtoms _).map (outputAtomEmbedding R.data R.wf selection true)
    exact fun selected => fixed (FreeRemainder.map_subset R selection _ selected)
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro selected
  unfold sourceSelectedAtoms at selected
  obtain ⟨other, member, same⟩ := Finset.mem_map.mp selected
  have decoded : other = R.atom atom :=
    (output.word.trace leaf.1).retainedAtomEmbedding.injective same
  rw [decoded] at member
  exact unselected (readback.mp member)


/-- Selected-atom membership for the same actual guarded prefix.
The root word inventory and current continuation are read through the
literal remainder embedding. This exposes the existing proof for the
remaining-speed invariant in HUB's Gaussian recursion. -/
theorem actual_build_prefix_selected_readback
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (guard : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    ∀ atom : R.data.incidence.Atom,
      R.atom atom ∈ selectedAtoms (wordSpine output leaf no33B).2 ↔
        atom ∈ selectedAtoms (actualBuildPrefixSpine output leaf no33B n).2 := by
  exact actual_prefix_selected_readback output leaf no33B n guard

end
end Boltzmann.Estimates.Section92ActualOriginalPrefixUnpaidSpeedAtoms
