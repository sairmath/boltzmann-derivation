module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback

/-!
# Physical layers along the actual canonical free-build prefix

The actual zero prefix is the root factory. Each subsequent prefix in the
original plan is the true free output exposed by actual_build_prefix_head.
The whole cut retains each physical layer, and its standalone restriction
reads the same layer through the literal inverse atom decoder. This gives
an induction along the actual composite atom embedding, then the deletion
trace reads the layer back to the ORIGINAL source.

Consumer: the HUB primitive child's physical time domain in (9.78). No
clock support, integral, numerical rate or arbitrary remainder invariant
is assumed or constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualWordCanonicalPrefixPhysicalLayers

open Classical Boltzmann.Molecule HardSphere.Proposition97Qualified
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word ActualProfileCutTree.P818
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open Section92ActualWordCanonicalThreeFrameReadback

noncomputable section

private theorem peel_atomLayer_source {target : MoleculeData}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (atom : (R.peel selection).data.incidence.Atom) :
    ((R.peel selection).data.layers.atomLayer atom).val =
      (R.data.layers.atomLayer (outputAtomEmbedding R.data R.wf selection true atom)).val := by
  let restriction := generalCutOutputRealization R.data R.wf selection true
  change ((generalCutOutputData R.data R.wf selection true).layers.atomLayer atom).val = _
  rw [outputAtomEmbedding_apply, generalCutOutputAtomEquiv_val]
  simpa only [Equiv.apply_symm_apply, AtomLayer.val_cast, generalCutData_atomLayer] using
    congrArg Subtype.val (restriction.atomLayer_map (restriction.atomEquiv.symm atom))

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Every atom of THIS actual build prefix retains its physical target
layer under its computed composite embedding. The length guard admits the
zero root even when the plan is empty, and every genuine remaining prefix. -/
theorem actual_build_prefix_atomLayer_target
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (valid : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    ∀ atom, (R.data.layers.atomLayer atom).val =
      ((output.word.target leaf.1).layers.atomLayer (R.atom atom)).val := by
  let target := output.word.target leaf.1
  let read : FreeRemainder target → Prop := fun R =>
    ∀ atom, (R.data.layers.atomLayer atom).val =
      (target.layers.atomLayer (R.atom atom)).val
  have prefixes : ∀ index, index = 0 ∨ index <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length →
      read (actualBuildPrefixFreeRemainder output leaf no33B index) := by
    intro index
    induction index with
    | zero =>
        intro _ atom
        rfl
    | succ index previous =>
        intro validIndex
        have more : index + 1 <
            (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length := by
          rcases validIndex with zero | before
          · omega
          · exact before
        have inherited := previous (Or.inr (Nat.lt_of_succ_lt more))
        let R := actualBuildPrefixFreeRemainder output leaf no33B index
        obtain ⟨node, next, _⟩ := actual_build_prefix_head output leaf no33B index more
        have peeled : read (R.peel node.selection) := by
          intro atom
          change ((R.peel node.selection).data.layers.atomLayer atom).val =
            (target.layers.atomLayer ((R.peel node.selection).atom atom)).val
          rw [FreeRemainder.peel_atom_apply]
          exact (peel_atomLayer_source R node.selection atom).trans
            (inherited (outputAtomEmbedding R.data R.wf node.selection true atom))
        exact Eq.mpr (congrArg read next) peeled
  exact prefixes n valid

/-- The same physical layer is the ORIGINAL source layer of the atom read
through the actual prefix and this word's retained deletion embedding. -/
theorem actual_build_prefix_atomLayer_original
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (valid : n = 0 ∨ n <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    ∀ atom, (R.data.layers.atomLayer atom).val =
      (source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val := by
  intro R atom
  have targetLayer := actual_build_prefix_atomLayer_target output leaf no33B n valid atom
  obtain ⟨bounds, sourceLayer⟩ := (output.word.trace leaf.1).atomLayer_retainedAtomEmbedding
  have originalLayer : ((output.word.target leaf.1).layers.atomLayer (R.atom atom)).val =
      (source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val := by
    simpa only [AtomLayer.val_cast] using congrArg Subtype.val (sourceLayer (R.atom atom))
  exact targetLayer.trans originalLayer

end
end Boltzmann.Estimates.ActualWordCanonicalPrefixPhysicalLayers
