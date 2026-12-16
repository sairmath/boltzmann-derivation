module

public import Boltzmann.Estimates.Section92ActualWordBuildPrefixB
public import Boltzmann.Estimates.Section92ActualSelectedAtomsB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Selected atoms along the actual extended build prefix

The selected-atom readback `actual_build_prefix_selected_readback` of
`Section92ActualOriginalPrefixUnpaidSpeedAtoms`, for words whose leaves may
carry `{33B}` components. Selected sites are read through the literal free
outputs of the actual extended refined build (`Section92ActualWordBuildPrefixB`).
A surviving atom is selected at the root exactly when it is selected in the
current continuation. Every actual node kind reads surviving selected atoms
through the same free decoder: a kept node and a `{33B}` node select no atom
(`selectedAtomsB`), and a selected head site cannot survive its own erase.

Consumer: HUB's remaining-speed Gaussian recursion on the extended co-spine.
The kept-head unpaid-speed packet (`actual_build_prefix_head_unpaid_speed_atoms`)
of the original module is not mirrored here. No `NoThirtyThreeB` is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalPrefixUnpaidSpeedAtomsB

open Classical Boltzmann.Molecule HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn)
open MoleculeData.GeneralCutComponents ActualProfileCutTree ActualProfileCutTree.P818
open Section92ActualWordBuildPrefixB Section92ActualSelectedAtomsB

noncomputable section

-- Every actual extended constructor reads surviving selected atoms through
-- the same free decoder. A kept or `{33B}` node selects nothing, and a
-- selected head site cannot survive its own erase.
private theorem actual_node_selected_free_iffB {target : MoleculeData}
    (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (nodeCases : ActualPrefixNodeCasesB R.data R.wf node)
    (free : CutTree (generalCutOutputData R.data R.wf node.selection true)
      (generalCutOutputData_wellFormed R.data R.wf node.selection true))
    (next : CoSpineB free)
    (atom : (generalCutOutputData R.data R.wf node.selection true).incidence.Atom) :
    outputAtomEmbedding R.data R.wf node.selection true atom ∈
        selectedAtomsB (node.node free next) ↔ atom ∈ selectedAtomsB next := by
  rcases nodeCases with kept | thirtyThreeB | selectedO | selectedC
  · rcases kept with ⟨selection, step, rfl⟩
    change outputAtomEmbedding R.data R.wf selection true atom ∈
      (selectedAtomsB next).map (outputAtomEmbedding R.data R.wf selection true) ↔ _
    exact Finset.mem_map' _
  · rcases thirtyThreeB with ⟨selection, leaf, rfl⟩
    change outputAtomEmbedding R.data R.wf selection true atom ∈
      (selectedAtomsB next).map (outputAtomEmbedding R.data R.wf selection true) ↔ _
    exact Finset.mem_map' _
  · rcases selectedO with ⟨other, deletion, shape, rfl⟩
    have different := (Finset.mem_erase.mp
      (FreeRemainder.outputAtom_mem R (Finset.univ.erase deletion.site.atom) atom)).1
    change outputAtomEmbedding R.data R.wf (Finset.univ.erase deletion.site.atom) true atom ∈
      insert deletion.site.atom ((selectedAtomsB next).map
        (outputAtomEmbedding R.data R.wf (Finset.univ.erase deletion.site.atom) true)) ↔ _
    simp only [Finset.mem_insert, different, false_or, Finset.mem_map']
  · rcases selectedC with ⟨site, kind, shape, rfl⟩
    have different := (Finset.mem_erase.mp
      (FreeRemainder.outputAtom_mem R (Finset.univ.erase site) atom)).1
    change outputAtomEmbedding R.data R.wf (Finset.univ.erase site) true atom ∈
      insert site ((selectedAtomsB next).map
        (outputAtomEmbedding R.data R.wf (Finset.univ.erase site) true)) ↔ _
    simp only [Finset.mem_insert, different, false_or, Finset.mem_map']

private theorem transport_prefix_selectedB {target : MoleculeData}
    (property : (R : FreeRemainder target) → CoSpineBOn R.data R.wf → Prop)
    {first second : FreeRemainder target} (same : first = second)
    (spine : CoSpineBOn first.data first.wf)
    (facts : property second
      (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) same) spine)) :
    property first spine := by
  cases same
  exact facts

variable {d : ℕ} {epsilon : ℝ} {source : InitialGainMolecule}
  {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d epsilon}

private theorem actual_prefix_selected_readbackB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (guard : n = 0 ∨ n <
      (refinePlanB select (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    ∀ atom : R.data.incidence.Atom,
      R.atom atom ∈ selectedAtomsB (outputCoSpineBCore output leaf select noTwo).2 ↔
        atom ∈ selectedAtomsB (actualBuildPrefixSpineB output leaf select noTwo n).2 := by
  let target := output.word.target leaf.1
  let property : (R : FreeRemainder target) → CoSpineBOn R.data R.wf → Prop :=
    fun R spine => ∀ atom,
      R.atom atom ∈ selectedAtomsB (outputCoSpineBCore output leaf select noTwo).2 ↔
        atom ∈ selectedAtomsB spine.2
  have prefixes : ∀ index, index = 0 ∨ index <
      (refinePlanB select (outputMolecule output.word leaf)).length →
      property (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
        (actualBuildPrefixSpineB output leaf select noTwo index) := by
    intro index
    induction index with
    | zero =>
        intro _
        exact fun _ => Iff.rfl
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlanB select (outputMolecule output.word leaf)).length := by
          rcases valid with zero | before
          · omega
          · exact before
        have inherited := previous (Or.inr (Nat.lt_of_succ_lt more))
        let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
        obtain ⟨node, remainderEq, nodeCases, spineEq, _⟩ :=
          actual_build_prefix_headB output leaf select noTwo index more
        let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) remainderEq)
            (actualBuildPrefixSpineB output leaf select noTwo (index + 1))
        have peeled : property (R.peel node.selection) next := by
          intro atom
          rw [FreeRemainder.peel_atom_apply]
          have current := inherited (outputAtomEmbedding R.data R.wf node.selection true atom)
          rw [spineEq] at current
          exact current.trans (actual_node_selected_free_iffB R node nodeCases next.1 next.2 atom)
        exact transport_prefix_selectedB property remainderEq
          (actualBuildPrefixSpineB output leaf select noTwo (index + 1)) peeled
  exact prefixes n guard

/-- Selected-atom membership for the same actual guarded extended prefix.
The root word inventory and current continuation are read through the
literal remainder embedding; a `{33B}` node, like a kept node, selects no
atom. This exposes the existing proof for the remaining-speed invariant in
HUB's Gaussian recursion. -/
theorem actual_build_prefix_selected_readbackB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (guard : n = 0 ∨ n <
      (refinePlanB select (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    ∀ atom : R.data.incidence.Atom,
      R.atom atom ∈ selectedAtomsB (outputCoSpineBCore output leaf select noTwo).2 ↔
        atom ∈ selectedAtomsB (actualBuildPrefixSpineB output leaf select noTwo n).2 := by
  exact actual_prefix_selected_readbackB output leaf select noTwo n guard

end
end Boltzmann.Estimates.Section92ActualOriginalPrefixUnpaidSpeedAtomsB
