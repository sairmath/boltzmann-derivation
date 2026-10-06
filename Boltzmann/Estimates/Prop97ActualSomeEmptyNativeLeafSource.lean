module

public import Boltzmann.Estimates.Prop97C12CertifiedOutput
public import Boltzmann.Estimates.Prop97ActualSomeMixedLeafProgramWord
public import Boltzmann.Estimates.Prop1217ActualChoiceOneWholeCutSourceIso
public import Boltzmann.Estimates.Prop1217ActualFreePairShapes
public import Boltzmann.Estimates.Prop1217ActualTallyOperation

/-!
The actual empty-support SOME slot executes its already selected whole
current tally. Pull that SAME ordered tally back through the literal
universal free-output atom decoder. Its legal cutting branch has the same
indexed pieces and all tree cells. The native physical restriction is
empty, so its lower certificate follows without selecting a physical datum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def wholeAtoms (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf Finset.univ true).incidence.Atom ≃ data.incidence.Atom :=
  (q1217ActualWholeSelectionOriginalIso data wf).incidenceIso.atomEquiv

private theorem whole_inverse_decode (data : MoleculeData) (wf : data.WellFormed)
    (a : data.incidence.Atom) :
    (generalCutOutputAtomEquiv data wf Finset.univ true ((wholeAtoms data wf).symm a)).val = a :=
  (wholeAtoms data wf).apply_symm_apply a

private def wholePull (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    Finset (generalCutOutputData data wf Finset.univ true).incidence.Atom :=
  S.map (wholeAtoms data wf).symm.toEmbedding

private theorem whole_pull_mem (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom)
    (a : (generalCutOutputData data wf Finset.univ true).incidence.Atom) :
    a ∈ wholePull data wf S ↔ wholeAtoms data wf a ∈ S := by
  simp only [wholePull, Finset.mem_map_equiv, Equiv.symm_symm]

private theorem whole_pull_image (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    (wholePull data wf S).image
      (fun a => (generalCutOutputAtomEquiv data wf Finset.univ true a).val) = S := by
  change (wholePull data wf S).image (wholeAtoms data wf) = S
  ext a
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, member, rfl⟩
    exact (whole_pull_mem data wf S b).mp member
  · intro member
    refine ⟨(wholeAtoms data wf).symm a, ?_, Equiv.apply_symm_apply _ _⟩
    exact (whole_pull_mem data wf S _).mpr (by simpa only [Equiv.apply_symm_apply] using member)

private theorem whole_native_state (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    (Finset.univ.filter fun a : (generalCutOutputData data wf Finset.univ true).incidence.Atom =>
      (generalCutOutputAtomEquiv data wf Finset.univ true a).val ∉ Finset.univ \ S) =
        wholePull data wf S := by
  ext a
  rw [whole_pull_mem, Finset.mem_filter]
  change (a ∈ Finset.univ ∧ wholeAtoms data wf a ∉ Finset.univ \ S) ↔
    wholeAtoms data wf a ∈ S
  simp only [Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]

private theorem whole_original_state {M : RawIncidence} (S : Finset M.Atom) :
    Finset.univ \ (Finset.univ \ S) = S := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]

private theorem whole_pull_subset (data : MoleculeData) (wf : data.WellFormed)
    {A S : Finset data.incidence.Atom} (inside : A ⊆ S) :
    wholePull data wf A ⊆ wholePull data wf S :=
  Finset.map_subset_map.mpr inside

private theorem whole_piece_thirtyThree (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (S A : Finset data.incidence.Atom)
    (inside : A ⊆ S) (shape : data.incidence.PieceIsThirtyThree S A) :
    (generalCutOutputData data wf Finset.univ true).incidence.PieceIsThirtyThree
      (wholePull data wf S) (wholePull data wf A) := by
  let F := generalCutOutputData data wf Finset.univ true
  let e := wholeAtoms data wf
  obtain ⟨m, n, different, pair, bond, degreeM, degreeN⟩ := shape
  let m' := e.symm m
  let n' := e.symm n
  have nativeDifferent : m' ≠ n' := fun equal => different (e.symm.injective equal)
  have nativePair : wholePull data wf A = {m', n'} := by
    rw [pair]
    simp only [wholePull, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
    rfl
  have memberM : m' ∈ wholePull data wf A := by rw [nativePair]; simp
  have memberN : n' ∈ wholePull data wf A := by rw [nativePair]; simp
  have contained := whole_pull_subset data wf inside
  have actualBond := q1217_actual_free_piece_bond_iff data wf Finset.univ
    (Finset.univ \ S) (Finset.subset_univ _) (wholePull data wf A) m' n'
      memberM memberN nativeDifferent
  rw [whole_native_state, whole_original_state, whole_pull_image] at actualBond
  have actualDegreeM := q1217_actual_free_piece_degree data wf regular Finset.univ
    (Finset.univ \ S) (Finset.subset_univ _) (wholePull data wf A)
      (by rw [whole_native_state]; exact contained) m' memberM
  have actualDegreeN := q1217_actual_free_piece_degree data wf regular Finset.univ
    (Finset.univ \ S) (Finset.subset_univ _) (wholePull data wf A)
      (by rw [whole_native_state]; exact contained) n' memberN
  rw [whole_native_state, whole_original_state, whole_pull_image] at actualDegreeM actualDegreeN
  refine ⟨m', n', nativeDifferent, nativePair, ?_, ?_, ?_⟩
  · apply actualBond.mpr
    simpa only [m', n', e, whole_inverse_decode] using bond
  · exact actualDegreeM.trans (by simpa only [m', e, whole_inverse_decode] using degreeM)
  · exact actualDegreeN.trans (by simpa only [n', e, whole_inverse_decode] using degreeN)

private theorem whole_piece_shapes (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (shape : data.incidence.PieceIsTwo S A ∨ data.incidence.PieceIsThree S A ∨
      data.incidence.PieceIsFour S A ∨ data.incidence.PieceIsThirtyThree S A) :
    (generalCutOutputData data wf Finset.univ true).incidence.PieceIsElementary
      (wholePull data wf S) (wholePull data wf A) := by
  let F := generalCutOutputData data wf Finset.univ true
  have singles := q1217_actual_free_singleton_shapes data wf regular Finset.univ
    (Finset.univ \ S) (Finset.subset_univ _) (wholePull data wf A)
      (by rw [whole_native_state]; exact whole_pull_subset data wf inside)
  rw [whole_native_state, whole_original_state, whole_pull_image] at singles
  rcases shape with two | three | four | pair
  · exact F.incidence.pieceIsElementary_of_pieceIsTwo (singles.1 two)
  · exact F.incidence.pieceIsElementary_of_pieceIsThree (singles.2.1 three)
  · exact F.incidence.pieceIsElementary_of_pieceIsFour (singles.2.2 four)
  · exact F.incidence.pieceIsElementary_of_pieceIsThirtyThree
      (whole_piece_thirtyThree data wf regular S A inside pair)

private theorem whole_piece_thirtyThreeB (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (shape : data.incidence.PieceIsThirtyThreeB S A) :
    (generalCutOutputData data wf Finset.univ true).incidence.PieceIsThirtyThreeB
      (wholePull data wf S) (wholePull data wf A) := by
  have subtype := q1217_actual_free_thirtyThreeA_iff data wf regular Finset.univ
    (Finset.univ \ S) (Finset.subset_univ _) (wholePull data wf A)
      (by rw [whole_native_state]; exact whole_pull_subset data wf inside)
  rw [whole_native_state, whole_original_state, whole_pull_image] at subtype
  exact ⟨whole_piece_thirtyThree data wf regular S A inside shape.1,
    fun nativeA => shape.2 (subtype.mp nativeA)⟩

private theorem whole_pull_remaining (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom)
    (steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom)) :
    (generalCutOutputData data wf Finset.univ true).incidence.proposition1217Remaining
      (wholePull data wf S) (steps.map fun sa => (wholePull data wf sa.1, wholePull data wf sa.2)) =
        wholePull data wf (data.incidence.proposition1217Remaining S steps) := by
  induction steps generalizing S with
  | nil => rfl
  | cons sa rest ih =>
      change (generalCutOutputData data wf Finset.univ true).incidence.proposition1217Remaining
        (wholePull data wf S \ wholePull data wf sa.2)
        (rest.map fun old => (wholePull data wf old.1, wholePull data wf old.2)) =
          wholePull data wf (data.incidence.proposition1217Remaining (S \ sa.2) rest)
      have difference : wholePull data wf (S \ sa.2) =
          wholePull data wf S \ wholePull data wf sa.2 := by
        simp only [wholePull, Finset.map_sdiff]
      rw [← difference]
      exact ih (S \ sa.2)

private def wholePullTally (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (T : data.incidence.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
      data.incidence.PieceIsThirtyThree sa.1 sa.2) :
    (generalCutOutputData data wf Finset.univ true).incidence.proposition1217Tally where
  start := wholePull data wf T.start
  steps := T.steps.map fun sa => (wholePull data wf sa.1, wholePull data wf sa.2)
  piece_subset := by
    intro sa member
    obtain ⟨old, recorded, rfl⟩ := List.mem_map.mp member
    exact whole_pull_subset data wf (T.piece_subset old recorded)
  elementary := by
    intro sa member
    obtain ⟨old, recorded, rfl⟩ := List.mem_map.mp member
    exact whole_piece_shapes data wf regular old.1 old.2 (T.piece_subset old recorded) (shapes old recorded)
  chain := by
    apply List.isChain_map_of_isChain _ _ T.chain
    intro sa sb link
    change wholePull data wf sb.1 = wholePull data wf sa.1 \ wholePull data wf sa.2
    rw [link]
    simp only [wholePull, Finset.map_sdiff]
  head := by
    intro sa member
    have mapped : (T.steps.map fun old => (wholePull data wf old.1, wholePull data wf old.2)).head? = some sa := member
    rw [List.head?_map] at mapped
    obtain ⟨old, originalHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
    change wholePull data wf old.1 = wholePull data wf T.start
    rw [T.head old originalHead]
  complete := by
    rw [whole_pull_remaining, T.complete]
    exact Finset.map_empty _

private theorem pullback_cut_list {M N : RawIncidence} {V W : Type}
    (e : M.Atom ≃ N.Atom) :
    ∀ (pieces : List (Finset N.Atom)) (k : ℕ),
      (Branch.cutList (OperationTree.branchOfCuts M V
        (pieces.map fun A => A.map e.symm.toEmbedding) k)).map
          (fun cut => (cut.1, cut.2.map e.toEmbedding)) =
        Branch.cutList (OperationTree.branchOfCuts N W pieces k)
  | [], _ => rfl
  | A :: rest, k => by
      have back : (A.map e.symm.toEmbedding).map e.toEmbedding = A := by
        ext a
        simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
      simp only [List.map_cons, OperationTree.branchOfCuts, Branch.cutList]
      rw [back, pullback_cut_list e rest (k + 1)]

private theorem cutting_cells {M : RawIncidence} {V : Type} :
    ∀ {tree : OperationTree M V} (branch : tree.Branch),
      tree.IsCuttingSequence → Branch.cells branch = Set.univ
  | _, .leaf, _ => rfl
  | .cut _ _ _, .cut branch, cutting => cutting_cells branch cutting
  | .split _ _ _, .split _ _, cutting => False.elim cutting

/-- Pull back the SAME actual whole-target tally of the empty SOME cutting
slot. Its native program executes the literal mapped ordered pieces; the
empty physical cell supplies native lower data without a datum premise. -/
theorem q97_actual_some_empty_native_leaf_source
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon) (word : Word source d) (leaf : Leaf word)
    (regular : (word.target leaf.1).incidence.IsRegular)
    (T : (word.target leaf.1).incidence.proposition1217Tally) (whole : T.start = Finset.univ)
    (shapes : ∀ sa ∈ T.steps, (word.target leaf.1).incidence.PieceIsTwo sa.1 sa.2 ∨
      (word.target leaf.1).incidence.PieceIsThree sa.1 sa.2 ∨
      (word.target leaf.1).incidence.PieceIsFour sa.1 sa.2 ∨
      (word.target leaf.1).incidence.PieceIsThirtyThree sa.1 sa.2)
    (sameOutput : outputMolecule word leaf = q1217TallyComponents T)
    (sameCuts : Branch.cutList leaf.2 = Branch.cutList (OperationTree.branchOfCuts
      (word.target leaf.1).incidence (Definition73RealAssociatedVariables d (word.target leaf.1).incidence)
        (T.steps.map Prod.snd) 0))
    (sameCells : Branch.cells leaf.2 = Set.univ)
    (blank : (goodnessContext input word leaf).restriction = ∅) :
    Nonempty (C12NativeLeafSource input word leaf) := by
  let data := word.target leaf.1
  let wf := (word.trace leaf.1).target_wellFormed
  let F := generalCutOutputData data wf Finset.univ true
  let nativeT := wholePullTally data wf regular T shapes
  let program := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (nativeT.steps.map Prod.snd) 0
  let native := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
    (nativeT.steps.map Prod.snd) 0
  have nativeWhole : nativeT.start = Finset.univ := by
    change wholePull data wf T.start = Finset.univ
    rw [whole]
    exact Finset.map_univ_equiv _
  obtain ⟨cutting, _one, legal, actual⟩ := q1217_actual_tally_operation
    (Definition94Variables d F.incidence) nativeT (∅ : Set (Definition94Variables d F.incidence))
  rw [nativeWhole] at legal actual
  have nativeCells : Branch.cells native = Set.univ := cutting_cells native cutting
  have _sameCutExecution : (Branch.cutList native).map
      (fun cut => (cut.1, cut.2.map (wholeAtoms data wf).toEmbedding)) = Branch.cutList leaf.2 := by
    rw [sameCuts]
    have pieces : (T.steps.map Prod.snd).map (fun A => A.map (wholeAtoms data wf).symm.toEmbedding) =
        nativeT.steps.map Prod.snd := by
      simp only [nativeT, wholePullTally, wholePull, List.map_map, Function.comp_def]
      rfl
    have pull := pullback_cut_list (V := Definition94Variables d F.incidence)
      (W := Definition73RealAssociatedVariables d data.incidence)
      (wholeAtoms data wf) (T.steps.map Prod.snd) 0
    rw [pieces] at pull
    exact pull
  refine ⟨{ freeSet := Finset.univ
            program := program
            native := native
            start := ∅
            legal := legal
            cells := ?_
            restriction := ?_
            thirtyThreeB := ?_
            nativeLower := ?_ }⟩
  · rw [sameCells, nativeCells, Set.preimage_univ]
  · rw [blank, Set.image_empty, Branch.run_restriction, Set.empty_inter]
  · intro i X atX kind
    rw [sameOutput, q1217TallyComponents, List.getElem?_map] at atX
    obtain ⟨sa, atStep, sameX⟩ := Option.map_eq_some_iff.mp atX
    have recorded : sa ∈ T.steps := List.mem_of_getElem? atStep
    let Y : F.incidence.CutComponent :=
      (CutComponent.remainderOf F.incidence (wholePull data wf sa.1)).piece (wholePull data wf sa.2)
    have nativeAt : (q1217TallyComponents nativeT)[i]? = some Y := by
      simp only [q1217TallyComponents, nativeT, wholePullTally, List.map_map,
        List.getElem?_map, atStep, Option.map_some, Y, Function.comp_apply]
      rfl
    have originalKind : data.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
      apply (CutComponent.piece_remainderOf_isThirtyThreeB_iff data.incidence
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mp
      rwa [sameX]
    have nativeKind : Y.IsThirtyThreeB := by
      apply (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
        (generalCutOutputData_wellFormed data wf Finset.univ true).linePathWellFormed
        (generalCutOutputData_wellFormed data wf Finset.univ true).parentAcyclic
        (generalCutOutputData_isRegular data wf Finset.univ regular true)
        (wholePull data wf sa.1) (wholePull data wf sa.2)).mpr
      exact whole_piece_thirtyThreeB data wf regular sa.1 sa.2 (T.piece_subset sa recorded) originalKind
    refine ⟨Y, ?_, nativeKind, ?_⟩
    · rw [actual]
      exact nativeAt
    · rw [← sameX]
      change sa.2 = (wholePull data wf sa.2).map (ActualProfileCutTree.P818.outputAtomEmbedding data wf Finset.univ true)
      ext a
      simp only [Finset.mem_map]
      constructor
      · intro member
        refine ⟨(wholeAtoms data wf).symm a, ?_, ?_⟩
        · exact (whole_pull_mem data wf sa.2 _).mpr
            (by simpa only [Equiv.apply_symm_apply] using member)
        · exact (wholeAtoms data wf).apply_symm_apply a
      · rintro ⟨b, member, rfl⟩
        exact (whole_pull_mem data wf sa.2 b).mp member
  · intro _j _Y _atY _kind state inside
    rw [Branch.run_restriction] at inside
    exact False.elim (Set.notMem_empty state inside.1)

end
end Boltzmann.HardSphere.Proposition97Qualified
