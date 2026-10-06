module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordSelect

/-!
# The original speed atom of an actual unselected three head

The selected source atoms are the literal retained images of the selected
atoms of the same word. A legal run has disjoint component atoms, so an
unselected singleton component cannot share its atom with a selected normal
three component. The genuine retained-atom embedding preserves this
exclusion on the original source. This supplies the index of the head's own
factor in the remaining original speed product used by the same lift.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalKeptSpeedAtoms

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition.Reorder.Word

noncomputable section

variable {d : ℕ} {epsilon : ℝ} {source : InitialGainMolecule}
  {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d epsilon}

/-- The actual unselected three head occupies its own original atom in
the complement of the same word's selected source atoms. -/
theorem actual_unselected_three_original_speed_atom
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (unselected : normalThreeSelect output leaf i = false) :
    (output.word.trace leaf.1).retainedAtomEmbedding site ∈
      Finset.univ \ sourceSelectedAtoms output leaf no33B := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro selected
  unfold sourceSelectedAtoms at selected
  obtain ⟨kept, keptSelected, same⟩ := Finset.mem_map.mp selected
  have decoded : kept = site :=
    (output.word.trace leaf.1).retainedAtomEmbedding.injective same
  rw [decoded] at keptSelected
  obtain ⟨j, Y, lookupY, atomsY, _, normalY⟩ :=
    (mem_selectedAtoms_wordSpine output leaf no33B site).mp keptSelected
  have sameIndex : i = j := by
    by_contra different
    obtain ⟨hi, readX⟩ := List.getElem?_eq_some_iff.mp lookup
    obtain ⟨hj, readY⟩ := List.getElem?_eq_some_iff.mp lookupY
    have disjoint : (outputMolecule output.word leaf).Pairwise
        (fun first second => Disjoint first.atoms second.atoms) :=
      MixedFixedRootComposition.Blocks.pairwiseDisjoint_run leaf.2 _ (output.legal leaf)
        (MixedFixedRootComposition.Blocks.pairwiseDisjoint_initial _)
    have pairwise := List.pairwise_iff_getElem.mp disjoint
    have separated : Disjoint X.atoms Y.atoms := by
      rcases Nat.lt_or_gt_of_ne different with before | after
      · simpa only [readX, readY] using pairwise i j hi hj before
      · simpa only [readX, readY] using (pairwise j i hj hi after).symm
    have atX : site ∈ X.atoms := by rw [atoms]; exact Finset.mem_singleton_self site
    have atY : site ∈ Y.atoms := by rw [atomsY]; exact Finset.mem_singleton_self site
    exact Finset.disjoint_left.mp separated atX atY
  subst j
  rw [lookup, Option.some.injEq] at lookupY
  subst Y
  have flagged := (normalThreeSelect_iff output leaf i).mpr
    ⟨X, lookup, three, normalY⟩
  rw [unselected] at flagged
  cases flagged

end
end Boltzmann.Estimates.Section92ActualOriginalKeptSpeedAtoms
