module

public import Boltzmann.Molecule.Cutting.ToyGoodnessRefinement
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries

/-!
# Goodness on the raw outputs of all disjoint chronological cut records

The existing universal state-and-piece predicate is equivalent to goodness
on each existing refinement raw carrier of every disjoint cut list, starting
with all original atoms remaining. Shape and goodness are transported through
the original atom, port, and edge maps. The converse realizes any `A ⊆ S` by
first cutting the complement of `S` and then cutting `A`, retaining state `S`.

This is a calibration of the existing recorder and predicates. It does not
construct complete labeled/path-well-formed molecules for arbitrary raw
outputs or a complete labeled operation sequence. Nor does it assert that a
particular UP/DOWN algorithm produces every such list, that the other outputs
admit an all-elementary completion, or any counting bound. The output support
is the image of the same original support under the existing reader. No
full-input or physical-support identification is imposed, and no equivalence
with the full paper's operational scope is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

private theorem toy_twoCut_records (M : RawIncidence) (S A : Finset M.Atom) :
    toyRefinementEntries (⟨Finset.univ, ∅, ∅⟩ : M.UpState)
        [Finset.univ \ S, A] =
      [(⟨Finset.univ, ∅, ∅⟩, Finset.univ \ S), (⟨S, ∅, ∅⟩, A)] := by
  classical
  have hremaining : (Finset.univ : Finset M.Atom) \ (Finset.univ \ S) = S := by
    ext a
    simp
  simp only [toyRefinementEntries]
  rw [hremaining]

private theorem toy_allThirtyThreeGood_iff_records (M : RawIncidence)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    M.ToyAllThirtyThreeGood layers d epsilon support ↔
      ∀ cuts : List (Finset M.Atom), cuts.Pairwise Disjoint →
        ∀ entry ∈ toyRefinementEntries (⟨Finset.univ, ∅, ∅⟩ : M.UpState) cuts,
          M.PieceIsThirtyThree entry.1.remaining entry.2 →
          M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2 := by
  classical
  constructor
  · intro hgood cuts hdis entry he hshape
    obtain ⟨B, _, hremaining, hcut⟩ := M.toyRefinementEntries_position
      (A := Finset.univ) (⟨Finset.univ, ∅, ∅⟩ : M.UpState) cuts
      (fun _ _ => Finset.subset_univ _) hdis entry he
    apply hgood _ _ ?_ hshape
    simpa only [hremaining] using hcut
  · intro hgood S A hAS hshape
    have hdis : [Finset.univ \ S, A].Pairwise Disjoint := by
      apply List.pairwise_cons.mpr
      refine ⟨?_, by simp⟩
      intro B hB
      obtain rfl := List.mem_singleton.mp hB
      exact Finset.disjoint_left.mpr fun a ha hA =>
        (Finset.mem_sdiff.mp ha).2 (hAS hA)
    have he : ((⟨S, ∅, ∅⟩ : M.UpState), A) ∈
        toyRefinementEntries (⟨Finset.univ, ∅, ∅⟩ : M.UpState)
          [Finset.univ \ S, A] := by
      rw [toy_twoCut_records]
      simp
    exact hgood [Finset.univ \ S, A] hdis ((⟨S, ∅, ∅⟩ : M.UpState), A) he hshape

private theorem toy_output_shape
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    (M.toyRefinementPiece S A).PieceIsThirtyThree Finset.univ Finset.univ ↔
      M.PieceIsThirtyThree S A := by
  have hAA : A ⊆ A \ (∅ : Finset M.Atom) := by simp
  simpa only [Finset.sdiff_empty,
    M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] using
    M.toyRefinementPiece_nested_thirtyThree hpath hC hAS
      (Finset.empty_subset A) hAA

private theorem toy_output_goodness
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    (M.toyRefinementPiece S A).ToyGoodThirtyThree
      (M.toyRefinementLayerReaders layers S A) d epsilon
      (M.toyFreeAssociatedReader d A '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support S A := by
  have hAA : A ⊆ A \ (∅ : Finset M.Atom) := by simp
  simpa only [Finset.sdiff_empty,
    M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] using
    M.toyRefinementPiece_nested_goodThirtyThree hpath hC layers d epsilon support hAS
      (Finset.empty_subset A) hAA

/-- Universal original-state goodness is equivalent to goodness on every
thirty-three refinement raw carrier of every disjoint cut list. The actual
original atom/port/edge maps preserve the cut forms and read the image of the
same support. This does not certify complete labeled cut molecules, a
specific algorithm, an all-elementary completion, or a numerical bound. -/
theorem toy_allThirtyThreeGood_iff_refinementEntries (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (layers : LayerData M) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    M.ToyAllThirtyThreeGood layers d epsilon support ↔
      ∀ cuts : List (Finset M.Atom), cuts.Pairwise Disjoint →
        ∀ entry ∈ toyRefinementEntries (⟨Finset.univ, ∅, ∅⟩ : M.UpState) cuts,
          let F := M.toyRefinementPiece entry.1.remaining entry.2
          F.PieceIsThirtyThree Finset.univ Finset.univ →
          F.ToyGoodThirtyThree
            (M.toyRefinementLayerReaders layers entry.1.remaining entry.2) d epsilon
            (M.toyFreeAssociatedReader d entry.2 '' support) Finset.univ Finset.univ := by
  classical
  constructor
  · intro hgood cuts hdis entry he F hshape
    obtain ⟨B, _, hremaining, hcut⟩ := M.toyRefinementEntries_position
      (A := Finset.univ) (⟨Finset.univ, ∅, ∅⟩ : M.UpState) cuts
      (fun _ _ => Finset.subset_univ _) hdis entry he
    have hAS : entry.2 ⊆ entry.1.remaining := by
      simpa only [hremaining] using hcut
    apply (toy_output_goodness M hpath hC layers d epsilon support hAS).mpr
    exact hgood _ _ hAS ((toy_output_shape M hpath hC hAS).mp hshape)
  · intro hgood
    apply (toy_allThirtyThreeGood_iff_records M layers d epsilon support).mpr
    intro cuts hdis entry he hshape
    obtain ⟨B, _, hremaining, hcut⟩ := M.toyRefinementEntries_position
      (A := Finset.univ) (⟨Finset.univ, ∅, ∅⟩ : M.UpState) cuts
      (fun _ _ => Finset.subset_univ _) hdis entry he
    have hAS : entry.2 ⊆ entry.1.remaining := by
      simpa only [hremaining] using hcut
    apply (toy_output_goodness M hpath hC layers d epsilon support hAS).mp
    exact hgood cuts hdis entry he ((toy_output_shape M hpath hC hAS).mpr hshape)

end Boltzmann.Molecule.RawIncidence
