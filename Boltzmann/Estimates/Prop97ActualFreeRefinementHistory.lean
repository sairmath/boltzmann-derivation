module

public import Boltzmann.Estimates.Prop97ActualFreeRefinementTransport
public import Boltzmann.Estimates.Prop1217ActualFreeEarlierLivePortReflection

/-!
# Literal history of the same actual free refinement branch

Replay the cuts of the actual raw branch with labels `(V, B)`.  A free
piece keeps `V`; its remainder uses `V \ E`.  The complete components,
including their broken segments, are thereby read on the original molecule.
The fixed side of the first whole cut remains the final suffix.  No tree,
tally, refiner, goodness certificate or numerical budget is selected here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree.P818

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

private abbrev HistoryLabel (α : Type) := Finset α × Finset α

private def optionalLabel {α : Type} [DecidableEq α] (V B : Finset α) :
    List (HistoryLabel α) := if B = ∅ then [] else [(V, B)]

private def cutLabels {α : Type} [DecidableEq α]
    (steps : List (HistoryLabel α)) (i : ℕ) (E : Finset α) : List (HistoryLabel α) :=
  match List.get?Internal steps i with
  | none => steps
  | some sa => steps.take i ++ optionalLabel sa.1 E ++
      optionalLabel (sa.1 \ E) (sa.2 \ E) ++ steps.drop (i + 1)

private def ValidLabels {α : Type} [DecidableEq α]
    (steps : List (HistoryLabel α)) : Prop :=
  ∀ sa ∈ steps, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅

private def nativePiece (M : RawIncidence) (sa : HistoryLabel M.Atom) : M.CutComponent :=
  (CutComponent.remainderOf M sa.1).piece sa.2

private def sourceState (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (V : Finset (generalCutOutputData N wf A true).incidence.Atom) :
    Finset N.incidence.Atom :=
  Finset.univ \ (A \ V.map (outputAtomEmbedding N wf A true))

private def parentPiece (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (sa : HistoryLabel (generalCutOutputData N wf A true).incidence.Atom) :
    N.incidence.CutComponent :=
  (CutComponent.remainderOf N.incidence (sourceState N wf A sa.1)).piece
    (sa.2.map (outputAtomEmbedding N wf A true))

private theorem mem_optionalLabel {α : Type} [DecidableEq α]
    (sa : HistoryLabel α) (V B : Finset α) :
    sa ∈ optionalLabel V B ↔ sa = (V, B) ∧ B ≠ ∅ := by
  by_cases empty : B = ∅ <;> simp [optionalLabel, empty]

private theorem optionalLabel_map {α : Type} [DecidableEq α]
    (M : RawIncidence) (e : α ↪ M.Atom)
    (make : HistoryLabel α → M.CutComponent)
    (atoms : ∀ sa, (make sa).atoms = sa.2.map e) (V B : Finset α) :
    (optionalLabel V B).map make = CutMolecule.optional (make (V, B)) := by
  by_cases empty : B = ∅ <;> simp [optionalLabel, CutMolecule.optional, atoms, empty]

private theorem cutLabels_valid {α : Type} [DecidableEq α]
    (steps : List (HistoryLabel α)) (valid : ValidLabels steps)
    {i : ℕ} {sa : HistoryLabel α} (atIndex : List.get?Internal steps i = some sa)
    {E : Finset α} (subset : E ⊆ sa.2) : ValidLabels (cutLabels steps i E) := by
  have old := valid sa (List.mem_of_getElem? atIndex)
  intro sb member
  simp only [cutLabels, atIndex, List.mem_append, or_assoc] at member
  rcases member with before | piece | remainder | after
  · exact valid sb (List.mem_of_mem_take before)
  · obtain ⟨rfl, nonempty⟩ := (mem_optionalLabel sb sa.1 E).mp piece
    exact ⟨subset.trans old.1, nonempty⟩
  · obtain ⟨rfl, nonempty⟩ :=
      (mem_optionalLabel sb (sa.1 \ E) (sa.2 \ E)).mp remainder
    refine ⟨?_, nonempty⟩
    intro atom member
    exact Finset.mem_sdiff.mpr ⟨old.1 (Finset.mem_sdiff.mp member).1,
      (Finset.mem_sdiff.mp member).2⟩
  · exact valid sb (List.mem_of_mem_drop after)

private theorem piece_remainder (M : RawIncidence) (C : M.CutComponent)
    (B E : Finset M.Atom) :
    (C.piece B).remainder E = (C.remainder E).piece (B \ E) := rfl

private theorem nativePiece_piece (M : RawIncidence) (sa : HistoryLabel M.Atom)
    (E : Finset M.Atom) : (nativePiece M sa).piece E = nativePiece M (sa.1, E) := rfl

private theorem nativePiece_remainder (M : RawIncidence) (sa : HistoryLabel M.Atom)
    (E : Finset M.Atom) :
    (nativePiece M sa).remainder E = nativePiece M (sa.1 \ E, sa.2 \ E) := by
  unfold nativePiece
  rw [piece_remainder, CutComponent.remainder_remainderOf]

private theorem sourceState_sdiff (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (V E : Finset (generalCutOutputData N wf A true).incidence.Atom)
    (subset : E ⊆ V) :
    sourceState N wf A (V \ E) =
      sourceState N wf A V \ E.map (outputAtomEmbedding N wf A true) := by
  let e := outputAtomEmbedding N wf A true
  have mappedSubset : E.map e ⊆ V.map e := Finset.map_subset_map.mpr subset
  have owned : E.map e ⊆ A := by
    intro atom member
    obtain ⟨a, _member, rfl⟩ := Finset.mem_map.mp member
    exact of_decide_eq_true (generalCutOutputAtomEquiv N wf A true a).property
  unfold sourceState
  rw [Finset.map_sdiff]
  ext atom
  have inV := mappedSubset (x := atom)
  have inA := owned (x := atom)
  dsimp only [e] at inV inA
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

private theorem parentPiece_piece (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (sa : HistoryLabel (generalCutOutputData N wf A true).incidence.Atom)
    (E : Finset (generalCutOutputData N wf A true).incidence.Atom) :
    (parentPiece N wf A sa).piece (E.map (outputAtomEmbedding N wf A true)) =
      parentPiece N wf A (sa.1, E) := rfl

private theorem parentPiece_remainder (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (sa : HistoryLabel (generalCutOutputData N wf A true).incidence.Atom)
    (E : Finset (generalCutOutputData N wf A true).incidence.Atom)
    (subset : E ⊆ sa.2) (inside : sa.2 ⊆ sa.1) :
    (parentPiece N wf A sa).remainder (E.map (outputAtomEmbedding N wf A true)) =
      parentPiece N wf A (sa.1 \ E, sa.2 \ E) := by
  unfold parentPiece
  rw [piece_remainder, CutComponent.remainder_remainderOf,
    sourceState_sdiff N wf A sa.1 E (subset.trans inside), Finset.map_sdiff]

private theorem cutLabels_map {α : Type} [DecidableEq α]
    (M : RawIncidence) (e : α ↪ M.Atom)
    (make : HistoryLabel α → M.CutComponent)
    (atoms : ∀ sa, (make sa).atoms = sa.2.map e)
    (piece : ∀ sa E, (make sa).piece (E.map e) = make (sa.1, E))
    (remainder : ∀ sa E, E ⊆ sa.2 → sa.2 ⊆ sa.1 →
      (make sa).remainder (E.map e) = make (sa.1 \ E, sa.2 \ E))
    (steps : List (HistoryLabel α)) (valid : ValidLabels steps)
    {i : ℕ} {sa : HistoryLabel α} (atIndex : List.get?Internal steps i = some sa)
    {E : Finset α} (subset : E ⊆ sa.2) :
    (cutLabels steps i E).map make = CutMolecule.cutAt (steps.map make) i (E.map e) := by
  change steps[i]? = some sa at atIndex
  have getMapped : List.get?Internal (steps.map make) i = some (make sa) := by
    change (steps.map make)[i]? = some (make sa)
    simp only [List.getElem?_map, atIndex, Option.map_some]
  rw [CutMolecule.cutAt_eq_append _ getMapped]
  simp only [cutLabels, List.get?Internal_eq_getElem?, atIndex,
    List.map_append, List.map_take, List.map_drop,
    optionalLabel_map M e make atoms, piece,
    remainder sa E subset (valid sa (List.mem_of_getElem? atIndex)).1]

private theorem native_cutLabels_map (M : RawIncidence)
    (steps : List (HistoryLabel M.Atom)) (valid : ValidLabels steps)
    {i : ℕ} {sa : HistoryLabel M.Atom} (atIndex : List.get?Internal steps i = some sa)
    {E : Finset M.Atom} (subset : E ⊆ sa.2) :
    (cutLabels steps i E).map (nativePiece M) =
      CutMolecule.cutAt (steps.map (nativePiece M)) i E := by
  simpa only [Finset.map_refl] using
    cutLabels_map M (Function.Embedding.refl _) (nativePiece M)
      (fun _ => (Finset.map_refl (s := _)).symm)
      (fun sa E => by simpa only [Finset.map_refl] using nativePiece_piece M sa E)
      (fun sa E _subset _inside => by
        simpa only [Finset.map_refl] using nativePiece_remainder M sa E)
      steps valid atIndex subset

private theorem cutAt_append_left (M : RawIncidence) (mol tail : M.CutMolecule)
    {i : ℕ} {C : M.CutComponent} (atIndex : List.get?Internal mol i = some C)
    (E : Finset M.Atom) :
    (mol ++ tail).cutAt i E = mol.cutAt i E ++ tail := by
  have bound := (List.getElem?_eq_some_iff.mp atIndex).1
  have getAppend : List.get?Internal (mol ++ tail) i = some C := by
    change (mol ++ tail)[i]? = some C
    rw [List.getElem?_append_left bound]
    exact atIndex
  rw [CutMolecule.cutAt_eq_append _ getAppend, CutMolecule.cutAt_eq_append _ atIndex,
    List.take_append_of_le_length bound.le,
    List.drop_append_of_le_length (Nat.succ_le_of_lt bound)]
  simp only [List.append_assoc]

private theorem parent_cutLabels_map (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (steps : List (HistoryLabel (generalCutOutputData N wf A true).incidence.Atom))
    (valid : ValidLabels steps)
    {i : ℕ} {sa : HistoryLabel (generalCutOutputData N wf A true).incidence.Atom}
    (atIndex : List.get?Internal steps i = some sa)
    {E : Finset (generalCutOutputData N wf A true).incidence.Atom} (subset : E ⊆ sa.2)
    (tail : N.incidence.CutMolecule) :
    CutMolecule.cutAt (steps.map (parentPiece N wf A) ++ tail) i
        (E.map (outputAtomEmbedding N wf A true)) =
      (cutLabels steps i E).map (parentPiece N wf A) ++ tail := by
  change steps[i]? = some sa at atIndex
  have getMapped : List.get?Internal (steps.map (parentPiece N wf A)) i =
      some (parentPiece N wf A sa) := by
    change (steps.map (parentPiece N wf A))[i]? = some (parentPiece N wf A sa)
    simp only [List.getElem?_map, atIndex, Option.map_some]
  rw [cutAt_append_left N.incidence _ tail getMapped]
  rw [← cutLabels_map N.incidence (outputAtomEmbedding N wf A true) (parentPiece N wf A)
    (fun _ => rfl) (parentPiece_piece N wf A) (parentPiece_remainder N wf A)
    steps valid atIndex subset]

private theorem transport_branch (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom) {U : Type} :
    ∀ {tree : OperationTree (generalCutOutputData N wf A true).incidence U}
      (branch : tree.Branch)
      (steps : List (HistoryLabel (generalCutOutputData N wf A true).incidence.Atom))
      (R : Set U) (tail : N.incidence.CutMolecule), ValidLabels steps →
      branch.Legal ⟨steps.map (nativePiece _), R⟩ →
      ∃ output, ValidLabels output ∧
        (branch.run ⟨steps.map (nativePiece _), R⟩).molecule = output.map (nativePiece _) ∧
        ((OperationTree.P818.Branch.cutList branch).map
          (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))).foldl
          (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
          (steps.map (parentPiece N wf A) ++ tail) = output.map (parentPiece N wf A) ++ tail
  | .leaf, .leaf, steps, _R, _tail, valid, _legal => ⟨steps, valid, rfl, rfl⟩
  | .cut i E _next, .cut branch, steps, R, tail, valid, legal => by
      obtain ⟨C, atComponent, subset⟩ := legal.1
      rw [List.getElem?_map, Option.map_eq_some_iff] at atComponent
      obtain ⟨sa, atIndex, same⟩ := atComponent
      rw [← same] at subset
      change E ⊆ sa.2 at subset
      have newValid := cutLabels_valid steps valid atIndex subset
      have nativeCut := native_cutLabels_map _ steps valid atIndex subset
      have laterLegal : branch.Legal ⟨(cutLabels steps i E).map (nativePiece _), R⟩ := by
        rw [nativeCut]
        exact legal.2
      obtain ⟨output, outputValid, nativeRun, parentRun⟩ :=
        transport_branch N wf A branch (cutLabels steps i E) R tail newValid laterLegal
      refine ⟨output, outputValid, ?_, ?_⟩
      · change (branch.run ⟨CutMolecule.cutAt (steps.map (nativePiece _)) i E, R⟩).molecule = _
        rw [← nativeCut]
        exact nativeRun
      · change ((OperationTree.P818.Branch.cutList branch).map
            (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))).foldl
            (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
            (CutMolecule.cutAt (steps.map (parentPiece N wf A) ++ tail) i
              (E.map (outputAtomEmbedding N wf A true))) = _
        rw [parent_cutLabels_map N wf A steps valid atIndex subset tail]
        exact parentRun
  | .split _ cases _next, .split j branch, steps, R, tail, valid, legal =>
      transport_branch N wf A branch steps (R ∩ cases j) tail valid legal.2

private theorem embedding_univ (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom) :
    (Finset.univ : Finset (generalCutOutputData N wf A true).incidence.Atom).map
      (outputAtomEmbedding N wf A true) = A := by
  rw [map_univ_output]
  ext atom
  simp

private theorem initial_native (M : RawIncidence) :
    (optionalLabel (Finset.univ : Finset M.Atom) Finset.univ).map (nativePiece M) =
      CutMolecule.optional (CutComponent.remainderOf M Finset.univ) := by
  have piece : nativePiece M (Finset.univ, Finset.univ) =
      CutComponent.remainderOf M Finset.univ := rfl
  simpa only [piece] using
    optionalLabel_map M (Function.Embedding.refl _) (nativePiece M)
      (fun _ => (Finset.map_refl (s := _)).symm) Finset.univ Finset.univ

private theorem initial_valid (M : RawIncidence) :
    ValidLabels (optionalLabel (Finset.univ : Finset M.Atom) Finset.univ) := by
  intro sa member
  obtain ⟨rfl, nonempty⟩ := (mem_optionalLabel sa _ _).mp member
  exact ⟨Finset.Subset.refl _, nonempty⟩

private theorem initial_parent (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom) :
    (optionalLabel
        (Finset.univ : Finset (generalCutOutputData N wf A true).incidence.Atom) Finset.univ).map
        (parentPiece N wf A) ++
      CutMolecule.optional (CutComponent.remainderOf N.incidence (Finset.univ \ A)) =
      (CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ)).cutAt 0 A := by
  rw [optionalLabel_map N.incidence (outputAtomEmbedding N wf A true)
    (parentPiece N wf A) (fun _ => rfl)]
  have state : sourceState N wf A Finset.univ = Finset.univ := by
    simp only [sourceState, embedding_univ, Finset.sdiff_self, Finset.sdiff_empty]
  have piece : parentPiece N wf A (Finset.univ, Finset.univ) =
      (CutComponent.remainderOf N.incidence Finset.univ).piece A := by
    simp only [parentPiece, state, embedding_univ]
  rw [piece]
  by_cases empty : (Finset.univ : Finset N.incidence.Atom) = ∅
  · have emptyA : A = ∅ := Finset.subset_empty.mp (empty ▸ Finset.subset_univ A)
    simp [CutMolecule.optional, CutMolecule.cutAt, CutComponent.remainderOf,
      CutComponent.piece, empty, emptyA]
  · rw [CutMolecule.optional_of_ne (CutComponent.remainderOf N.incidence Finset.univ) empty]
    change _ = [] ++ CutMolecule.optional ((CutComponent.remainderOf N.incidence Finset.univ).piece A) ++
      CutMolecule.optional ((CutComponent.remainderOf N.incidence Finset.univ).remainder A) ++ []
    rw [CutComponent.remainder_remainderOf]
    simp only [List.nil_append, List.append_nil]

private theorem initial_cut_prefix (N : MoleculeData) (A : Finset N.incidence.Atom) :
    (if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []).foldl
      (fun mol cut => CutMolecule.cutAt mol cut.1 cut.2)
      (CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ)) =
    (CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ)).cutAt 0 A := by
  by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
  · simp only [ite_eq_left nonempty, List.foldl_cons, List.foldl_nil]
  · have empty := not_ne_iff.mp nonempty
    simp [empty, CutMolecule.optional, CutMolecule.cutAt, CutComponent.remainderOf]

/-- Read the complete final native components and their earlier prefixes on
the original molecule, along the cuts of this very branch.  The final fixed
remainder is retained, and the atom-empty optional starting state is allowed.
The branch legality is the execution fact already produced for the actual
whole-UP/refinement/profile program; no good/normal or budget is assumed. -/
theorem actual_free_refinement_history
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    {U : Type} {program : OperationTree (generalCutOutputData N wf A true).incidence U}
    (branch : program.Branch) (R : Set U)
    (legal : branch.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf
        (generalCutOutputData N wf A true).incidence Finset.univ), R⟩) :
    let F := generalCutOutputData N wf A true
    let e := outputAtomEmbedding N wf A true
    let native := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf F.incidence sa.1).piece sa.2
    let parent := fun sa : Finset F.incidence.Atom × Finset F.incidence.Atom =>
      (CutComponent.remainderOf N.incidence
        (Finset.univ \ (A \ sa.1.map e))).piece (sa.2.map e)
    let nativeOutput := (branch.run
      ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩).molecule
    let originalOutput :=
      ((if (Finset.univ : Finset N.incidence.Atom) ≠ ∅ then [(0, A)] else []) ++
        (OperationTree.P818.Branch.cutList branch).map
          (fun (cut : ℕ × Finset F.incidence.Atom) => (cut.1, cut.2.map e))).foldl
        (fun (mol : N.incidence.CutMolecule) (cut : ℕ × Finset N.incidence.Atom) =>
          CutMolecule.cutAt mol cut.1 cut.2)
        (CutMolecule.optional (CutComponent.remainderOf N.incidence Finset.univ))
    ∃ steps : List (Finset F.incidence.Atom × Finset F.incidence.Atom),
      (∀ sa ∈ steps, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
      nativeOutput = steps.map native ∧
      originalOutput = steps.map parent ++
        CutMolecule.optional (CutComponent.remainderOf N.incidence (Finset.univ \ A)) ∧
      (∀ i : ℕ, i ≤ steps.length →
        nativeOutput.take i = (steps.take i).map native ∧
        originalOutput.take i = (steps.take i).map parent) ∧
      (∀ (i : ℕ) (sa : Finset F.incidence.Atom × Finset F.incidence.Atom),
        List.get?Internal steps i = some sa →
        List.get?Internal nativeOutput i = some (native sa) ∧
        List.get?Internal originalOutput i = some (parent sa)) := by
  intro F e native parent nativeOutput originalOutput
  let initial := optionalLabel (Finset.univ : Finset F.incidence.Atom) Finset.univ
  let tail := CutMolecule.optional (CutComponent.remainderOf N.incidence (Finset.univ \ A))
  have initialLegal : branch.Legal ⟨initial.map (nativePiece F.incidence), R⟩ := by
    rw [initial_native]
    exact legal
  obtain ⟨steps, valid, nativeRun, parentRun⟩ :=
    transport_branch N wf A branch initial R tail (initial_valid F.incidence) initialLegal
  have nativeEqual : nativeOutput = steps.map native := by
    rw [initial_native] at nativeRun
    exact nativeRun
  have parentEqual : originalOutput = steps.map parent ++ tail := by
    rw [initial_parent N wf A] at parentRun
    dsimp only [originalOutput]
    rw [List.foldl_append, initial_cut_prefix]
    exact parentRun
  refine ⟨steps, valid, nativeEqual, parentEqual, ?_, ?_⟩
  · intro i bound
    constructor
    · rw [nativeEqual, ← List.map_take]
    · rw [parentEqual, List.take_append_of_le_length (by simpa only [List.length_map] using bound),
        ← List.map_take]
  · intro i sa atIndex
    change steps[i]? = some sa at atIndex
    have bound := (List.getElem?_eq_some_iff.mp atIndex).1
    constructor
    · rw [nativeEqual]
      change (steps.map native)[i]? = some (native sa)
      simp only [List.getElem?_map, atIndex, Option.map_some]
    · rw [parentEqual]
      change (steps.map parent ++ tail)[i]? = some (parent sa)
      rw [List.getElem?_append_left (by simpa only [List.length_map] using bound)]
      simp only [List.getElem?_map, atIndex, Option.map_some]

end
end Boltzmann.HardSphere.Proposition97Qualified
