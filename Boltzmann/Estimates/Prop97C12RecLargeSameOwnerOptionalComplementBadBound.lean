module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeShapes

/-!
The same supplied original history has exactly the native Four count.
Keep the literal optional complement and charge its at-most-one Four piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.ActualProfileCutTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sameOwner_history_four_iff
    (N : MoleculeData) (wf : N.WellFormed) (regular : N.incidence.IsRegular)
    (Y : Finset N.incidence.Atom)
    (V B : Finset (generalCutOutputData N wf Y true).incidence.Atom) (inside : B ⊆ V) :
    ((CutComponent.remainderOf (generalCutOutputData N wf Y true).incidence V).piece B).IsFour ↔
      ((CutComponent.remainderOf N.incidence
        (Finset.univ \ (Y \ V.map (outputAtomEmbedding N wf Y true)))).piece
          (B.map (outputAtomEmbedding N wf Y true))).IsFour := by
  let F := generalCutOutputData N wf Y true
  let e := outputAtomEmbedding N wf Y true
  let atoms := generalCutOutputAtomEquiv N wf Y true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let D := Y \ V.map e
  have surviving : (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ D)) = V := by
    ext a
    have own : decode a ∈ Y := of_decide_eq_true (atoms a).property
    have mapped : decode a ∈ V.map e ↔ a ∈ V := by
      change e a ∈ V.map e ↔ a ∈ V
      simp
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      D, Finset.mem_sdiff, own, not_not] using mapped
  have insideD : D ⊆ Y := Finset.sdiff_subset
  have insideNative : B ⊆ Finset.univ.filter
      (fun a : F.incidence.Atom => decode a ∉ D) := by
    rw [surviving]
    exact inside
  have shapes := (p1218_lower_actual_free_piece_shapes N wf regular Y D insideD B
    insideNative).1
  change F.incidence.PieceIsFour (Finset.univ.filter
      (fun a : F.incidence.Atom => decode a ∉ D)) B ↔
    N.incidence.PieceIsFour (Finset.univ \ D) (B.image decode) at shapes
  have mapped : B.image decode = B.map e := by
    rw [Finset.map_eq_image]
    rfl
  have fwf : F.WellFormed := generalCutOutputData_wellFormed N wf Y true
  have freg : F.incidence.IsRegular := generalCutOutputData_isRegular N wf Y regular true
  rw [CutComponent.piece_remainderOf_isFour_iff F.incidence fwf.linePathWellFormed
      fwf.parentAcyclic freg V B,
    CutComponent.piece_remainderOf_isFour_iff N.incidence wf.linePathWellFormed
      wf.parentAcyclic regular]
  rw [surviving, mapped] at shapes
  simpa only [D, e] using shapes

theorem c12_recLarge_same_owner_optional_complement_bad_bound
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    let N := word.target leaf.1
    let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
    ∀ (Y : Finset N.incidence.Atom),
    let F := generalCutOutputData N wf Y true
    let e := outputAtomEmbedding N wf Y true
    let nativePiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
    let parentPiece := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf N.incidence
        (Finset.univ \ (Y \ sa.1.map e))).piece (sa.2.map e)
    ∀ (steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom)) (nativeFour : ℕ),
      (∀ sa ∈ steps, sa.2 ⊆ sa.1) →
      GoodnessContext.fourCount (steps.map nativePiece) = nativeFour →
      outputMolecule word leaf = steps.map parentPiece ++
        CutMolecule.optional (CutComponent.remainderOf N.incidence (Finset.univ \ Y)) →
      GoodnessContext.fourCount (steps.map parentPiece) = nativeFour ∧
        badCount word leaf ≤ nativeFour + 1 + GoodnessContext.emptyEndCount N.incidence := by
  intro N wf Y F e nativePiece parentPiece steps nativeFour valid nativeCount output
  have regular : N.incidence.IsRegular := N.incidence.isRegular_of_isFull
    ((word.trace leaf.1).target_isFull input.full)
  have sameFour : ∀ sa ∈ steps, (parentPiece sa).IsFour ↔ (nativePiece sa).IsFour := by
    intro sa member
    exact (sameOwner_history_four_iff N wf regular Y sa.1 sa.2 (valid sa member)).symm
  have prefixFour : GoodnessContext.fourCount (steps.map parentPiece) = nativeFour := by
    rw [← nativeCount]
    unfold GoodnessContext.fourCount
    simp only [List.filter_map, List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro sa member
    exact congrArg (fun p : Prop => decide p) (propext (sameFour sa member))
  refine ⟨prefixFour, ?_⟩
  let complement := CutMolecule.optional
    (CutComponent.remainderOf N.incidence (Finset.univ \ Y))
  have optionalLength : complement.length ≤ 1 := by
    dsimp only [complement]
    unfold CutMolecule.optional
    split <;> simp
  have optionalFour : GoodnessContext.fourCount complement ≤ 1 :=
    (List.length_filter_le _ _).trans optionalLength
  have appendFour : GoodnessContext.fourCount (steps.map parentPiece ++ complement) =
      GoodnessContext.fourCount (steps.map parentPiece) + GoodnessContext.fourCount complement := by
    simp only [GoodnessContext.fourCount, List.filter_append, List.length_append]
  change GoodnessContext.fourCount (outputMolecule word leaf) +
    GoodnessContext.emptyEndCount N.incidence ≤
      nativeFour + 1 + GoodnessContext.emptyEndCount N.incidence
  rw [output, appendFour, prefixFour]
  omega

end
end Boltzmann.HardSphere.Proposition97Qualified
