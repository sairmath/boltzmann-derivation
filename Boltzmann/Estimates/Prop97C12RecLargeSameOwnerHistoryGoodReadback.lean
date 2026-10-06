module

public import Boltzmann.Estimates.Prop97C12RecLargeSameOwnerExceptionalInventory
public import Boltzmann.Estimates.Prop97ActualFreeOldGoodReflection
public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop97LargeRootShapes

/-!
# Original good positions of the same Case B owner history

Keep the supplied marked tally, owner output and actual chronological history.
Its zero exceptional counters exclude the two exceptional native shapes.
The literal free-output decoder then classifies each parent prefix component
and reflects corrected-good positions at the identical original indices.
The optional complement is retained without a classification claim about it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sameOwner_parent_shape
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    ∀ (V B : Finset F.incidence.Atom) (_inside : B ⊆ V),
      ((CutComponent.remainderOf F.incidence V).piece B).IsElementary →
      ¬ ((CutComponent.remainderOf F.incidence V).piece B).IsThirtyThreeB →
      ¬ ((CutComponent.remainderOf F.incidence V).piece B).IsFortyFour →
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv data wf A true a).val
    let parent := (CutComponent.remainderOf data.incidence
      (Finset.univ \ (A \ V.image decode))).piece (B.image decode)
    parent.IsTwo ∨ parent.IsThree ∨ parent.IsFour ∨ parent.IsThirtyThreeA := by
  intro F V B inside elementary noB no44 decode parent
  let atoms := generalCutOutputAtomEquiv data wf A true
  let wfF : F.WellFormed := generalCutOutputData_wellFormed data wf A true
  have regularF : F.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf A regular true
  have injective : Function.Injective decode := fun _ _ same =>
    atoms.injective (Subtype.ext same)
  let D := A \ V.image decode
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have comparison := p1218_lower_actual_free_piece_shapes data wf regular A D
    Finset.sdiff_subset B (by rw [state]; exact inside)
  rw [state] at comparison
  have singleRead
      (shape : ((CutComponent.remainderOf F.incidence V).piece B).IsThree ∨
        ((CutComponent.remainderOf F.incidence V).piece B).IsFour) :
      parent.IsThree ∨ parent.IsFour := by
    have raw : F.incidence.PieceIsThree V B ∨ F.incidence.PieceIsFour V B := by
      rcases shape with three | four
      · exact Or.inl ((CutComponent.piece_remainderOf_isThree_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp three)
      · exact Or.inr ((CutComponent.piece_remainderOf_isFour_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp four)
    have one : B.card = 1 := by
      rcases shape with ⟨a, single, _degree⟩ | ⟨a, single, _degree⟩
      · rw [CutComponent.piece_atoms] at single
        rw [single, Finset.card_singleton]
      · rw [CutComponent.piece_atoms] at single
        rw [single, Finset.card_singleton]
    have original := comparison.2 (raw.elim Or.inl (fun h => Or.inr (Or.inl h)))
    rcases original with three | four | pair
    · exact Or.inl ((CutComponent.piece_remainderOf_isThree_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular (Finset.univ \ D)
        (B.image decode)).mpr three)
    · exact Or.inr ((CutComponent.piece_remainderOf_isFour_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular (Finset.univ \ D)
        (B.image decode)).mpr four)
    · obtain ⟨m, n, different, pairAtoms, _bond, _firstDegree, _secondDegree⟩ := pair
      have two : (B.image decode).card = 2 := by
        rw [pairAtoms, Finset.card_pair different]
      have card := Finset.card_image_of_injective B injective
      omega
  rcases elementary with two | three | four | pair | fortyFour
  · have raw := (CutComponent.piece_remainderOf_isTwo_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp two
    obtain ⟨a, single, atTwo⟩ := raw
    have nativeTwo : F.incidence.PieceIsTwoAt V {a} a := by
      rwa [single] at atTwo
    have member : a ∈ V := inside (by rw [single]; exact Finset.mem_singleton_self a)
    have survives : decode a ∉ D := by
      intro deleted
      exact (Finset.mem_sdiff.mp deleted).2 (Finset.mem_image.mpr ⟨a, member, rfl⟩)
    have originalTwo := p1218_actual_free_twoAt data wf regular A D Finset.sdiff_subset
      a survives (by rwa [state])
    have original : data.incidence.PieceIsTwo (Finset.univ \ D) (B.image decode) := by
      refine ⟨decode a, ?_, ?_⟩
      · rw [single, Finset.image_singleton]
      · simpa only [single, Finset.image_singleton] using originalTwo
    exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff data.incidence
      wf.linePathWellFormed wf.parentAcyclic regular (Finset.univ \ D)
      (B.image decode)).mpr original)
  · rcases singleRead (Or.inl three) with parentThree | parentFour
    · exact Or.inr (Or.inl parentThree)
    · exact Or.inr (Or.inr (Or.inl parentFour))
  · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff
      data.incidence wf.linePathWellFormed wf.parentAcyclic regular
      (Finset.univ \ D) (B.image decode)).mpr (comparison.1.mp
        ((CutComponent.piece_remainderOf_isFour_iff F.incidence wfF.linePathWellFormed
          wfF.parentAcyclic regularF V B).mp four)))))
  · have nativeA : ((CutComponent.remainderOf F.incidence V).piece B).IsThirtyThreeA := by
      by_contra notA
      exact noB ⟨pair, notA⟩
    have rawA := (CutComponent.piece_remainderOf_isThirtyThreeA_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp nativeA
    have originalA := p1218_actual_free_thirtyThreeA data wf regular A D Finset.sdiff_subset
      B (by rw [state]; exact inside) (by rwa [state])
    exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff
      data.incidence wf.linePathWellFormed wf.parentAcyclic regular
      (Finset.univ \ D) (B.image decode)).mpr originalA)))
  · exact False.elim (no44 fortyFour)

/-- Reflect corrected-good positions and classify the parent prefix of the
same supplied Case B refinement output. The supplied tally's original zero
counters and retained origins produce the exceptional inventory internally;
no classified-parent, desired-good or final-J premise is supplied. -/
theorem c12_recLarge_same_owner_history_good_readback
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    let data := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    ∀ (R : data.layers.Refinement) (empty : R.deleted = ∅)
      (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
        (R.thinLayer b).Le (R.thinLayer a))
      (lower upper : ThinLayer data.layers.bounds) {J : Type*}
      (X : J → Finset data.incidence.Atom),
    let A := data.incidence.p1211MarkedUnion (R.atomsThinIcc lower upper) X
    let F := generalCutOutputData data wf A true
    ∀ T : (data.toyCutOutput wf A true).incidence.proposition1217Tally,
      T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
    let actualT := q97ActualMarkedGeneralFreeTally data wf R empty ordered lower upper X T
    ∀ output : OperationTree.State F.incidence (Definition94Variables d F.incidence),
      (∀ Z ∈ output.molecule, 2 ≤ Z.atoms.card → Z ∈ q1217TallyComponents actualT) →
      (∀ Z ∈ output.molecule, Z.IsElementary) →
    ∀ history : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
      (∀ sa ∈ history, sa.2 ⊆ sa.1) →
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv data wf A true a).val
    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf data.incidence
        (Finset.univ \ (A \ sa.1.image decode))).piece (sa.2.image decode)
    output.molecule = history.map nativePiece →
    outputMolecule word leaf = history.map parentPiece ++
      CutMolecule.optional (CutComponent.remainderOf data.incidence (Finset.univ \ A)) →
    q1217ActualOutputState data wf A true d ''
      (goodnessContext input word leaf).restriction = output.restriction →
    let gain := q1217ActualOutputGain data wf A (inheritedGain word leaf) true
    let ctx : GoodnessContext d F.incidence :=
      ⟨epsilon, output.restriction, F.links, F.layers⟩
    (∀ (i : ℕ) (Z : F.incidence.CutComponent), output.molecule[i]? = some Z →
      ∃ (originalZ : (word.target leaf.1).incidence.CutComponent), (outputMolecule word leaf)[i]? = some originalZ ∧
        (InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
            (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalZ ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word leaf)
            (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalZ ∨
          GoodnessContext.IsBad originalZ)) ∧
    (∀ (i : ℕ) (Z : F.incidence.CutComponent), output.molecule[i]? = some Z →
      InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) Z →
      ∃ (originalZ : (word.target leaf.1).incidence.CutComponent), (outputMolecule word leaf)[i]? = some originalZ ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalZ) ∧
    (q1217ActualRefinementGoodPositions gain ctx output).card ≤
      goodComponentCount input word leaf := by
  intro data wf R empty ordered lower upper J X A F T noB no44 actualT output origins
    elementary history valid decode nativePiece parentPiece nativeSame parentSame imageSame gain ctx
  have regular : data.incidence.IsRegular :=
    data.incidence.isRegular_of_isFull ((word.trace leaf.1).target_isFull input.full)
  have inventory := c12_recLarge_same_owner_exceptional_inventory data wf regular R empty
    ordered lower upper X T noB no44 output.molecule origins
  have contextRead : ctx =
      (⟨epsilon, q1217ActualOutputState data wf A true d ''
        (goodnessContext input word leaf).restriction, F.links, F.layers⟩ :
        GoodnessContext d F.incidence) := by
    change (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) = _
    rw [imageSame]
  have entryRead (i : ℕ) (Z : F.incidence.CutComponent)
      (nativeAt : output.molecule[i]? = some Z) :
      ∃ sa, history[i]? = some sa ∧ Z = nativePiece sa ∧
        (outputMolecule word leaf)[i]? = some (parentPiece sa) ∧
        (outputMolecule word leaf).take i = (history.map parentPiece).take i := by
    have bound : i < history.length := by
      simpa only [nativeSame, List.length_map] using (List.getElem?_eq_some_iff.mp nativeAt).1
    let sa := history[i]'bound
    have atStep : history[i]? = some sa := List.getElem?_eq_getElem bound
    have mapped : output.molecule[i]? = some (nativePiece sa) := by
      rw [nativeSame]
      simp only [List.getElem?_map, atStep, Option.map_some]
    have sameZ : Z = nativePiece sa := Option.some.inj (nativeAt.symm.trans mapped)
    have sourceAt : (outputMolecule word leaf)[i]? = some (parentPiece sa) := by
      rw [parentSame, List.getElem?_append_left
        (by simpa only [List.length_map] using bound)]
      simp only [List.getElem?_map, atStep, Option.map_some]
    have sourceTake : (outputMolecule word leaf).take i = (history.map parentPiece).take i := by
      rw [parentSame, List.take_append_of_le_length
        (by simpa only [List.length_map] using bound.le)]
    exact ⟨sa, atStep, sameZ, sourceAt, sourceTake⟩
  have classifiedPrefix : ∀ i Z, output.molecule[i]? = some Z →
      ∃ originalZ, (outputMolecule word leaf)[i]? = some originalZ ∧
        (InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
            (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalZ ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain word leaf)
            (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalZ ∨
          GoodnessContext.IsBad originalZ) := by
    intro i Z nativeAt
    obtain ⟨sa, atStep, sameZ, sourceAt, _sourceTake⟩ := entryRead i Z nativeAt
    have member : Z ∈ output.molecule := List.mem_of_getElem? nativeAt
    have shape := sameOwner_parent_shape data wf regular A sa.1 sa.2
      (valid sa (List.mem_of_getElem? atStep))
      (by simpa only [sameZ] using elementary Z member)
      (by simpa only [sameZ] using (inventory Z member).1)
      (by simpa only [sameZ] using (inventory Z member).2)
    change (parentPiece sa).IsTwo ∨ (parentPiece sa).IsThree ∨
      (parentPiece sa).IsFour ∨ (parentPiece sa).IsThirtyThreeA at shape
    exact ⟨parentPiece sa, sourceAt,
      InitialGainGoodness.Component.largeRoot_classified_of_shape
        (inheritedGain word leaf) (goodnessContext input word leaf)
        ((outputMolecule word leaf).take i) shape⟩
  have positions : ∀ i Z, output.molecule[i]? = some Z →
      InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) Z →
      ∃ originalZ, (outputMolecule word leaf)[i]? = some originalZ ∧
        InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
          (goodnessContext input word leaf) ((outputMolecule word leaf).take i) originalZ := by
    intro i Z nativeAt good
    obtain ⟨sa, atStep, sameZ, sourceAt, sourceTake⟩ := entryRead i Z nativeAt
    rw [sameZ] at nativeAt good
    have member : nativePiece sa ∈ output.molecule := List.mem_of_getElem? nativeAt
    have inside := valid sa (List.mem_of_getElem? atStep)
    have harmless := inventory (nativePiece sa) member
    rw [contextRead, nativeSame] at good
    refine ⟨parentPiece sa, sourceAt, ?_⟩
    rcases good with old | ⟨shape, marked⟩
    · rcases old with three | pairA | pairB | fortyFour | four
      · have reflected := q97_actual_leaf_free_old_good_three input word leaf A
          history i sa.1 sa.2 atStep inside three
        change (goodnessContext input word leaf).IsGoodThree
          ((history.map parentPiece).take i) (parentPiece sa) at reflected
        exact Or.inl (Or.inl (sourceTake.symm ▸ reflected))
      · exact Or.inl (Or.inr (Or.inl (q97_actual_leaf_free_old_good_thirtyThreeA
          input word leaf A history i sa.1 sa.2 atStep inside pairA)))
      · exact False.elim (harmless.1 pairB.1)
      · exact False.elim (harmless.2 fortyFour.1)
      · have reflected := q97_actual_leaf_free_old_good_four input word leaf A
          history i sa.1 sa.2 atStep inside four
        change (goodnessContext input word leaf).IsGoodFour
          ((history.map parentPiece).take i) (parentPiece sa) at reflected
        exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (sourceTake.symm ▸ reflected)))))
    · exact (q97_actual_leaf_free_marked_component_good input word leaf A
        sa.1 sa.2 shape marked i sourceAt).2.2
  refine ⟨classifiedPrefix, positions, ?_⟩
  let indices := (List.range (outputMolecule word leaf).length).filter fun i =>
    decide (∃ Z, (outputMolecule word leaf)[i]? = some Z ∧
      InitialGainGoodness.Component.IsGood (inheritedGain word leaf)
        (goodnessContext input word leaf) ((outputMolecule word leaf).take i) Z)
  have subset : q1217ActualRefinementGoodPositions gain ctx output ⊆ indices.toFinset := by
    intro i member
    dsimp only [q1217ActualRefinementGoodPositions] at member
    obtain ⟨_inRange, Z, nativeAt, good⟩ := Finset.mem_filter.mp member
    change InitialGainGoodness.Component.IsGood gain ctx (output.molecule.take i) Z at good
    obtain ⟨originalZ, sourceAt, reflected⟩ := positions i Z nativeAt good
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp sourceAt).1, ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨originalZ, sourceAt, reflected⟩
  have cardinal := Finset.card_le_card subset
  have nodup : indices.Nodup := List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup nodup] at cardinal
  exact cardinal

end
end Boltzmann.HardSphere.Proposition97Qualified
