module

public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTally
public import Boltzmann.Estimates.ActualLayerPrefixPreservation
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback

/-!
# The SAME chosen pair's normal tally on its actual selected component

The original layer component and its fixed chosen pair produce the real
native Choice1 tally needed by the normal-tail integral consumers. The
source's ClauseC forests pass through the actual O-deletion prefix; the
existing Choice1 producer supplies the tally and its counters. Fullness,
regularity, NoTwo, native primitive orientation, the actual FortyFour
head, and the Two/Three/ThirtyThreeA tail are conclusions.

The native pair is the literal lift of the supplied original pair. This
file neither chooses another pair nor reconstructs a tally from an opaque
original Run. Its total reader field is only the proved Definition8.14
whole-cut prescription followed by the true free-output reader. It makes
no assertion that arbitrary physical port phases agree, and supplies no
source-map, integral bound, or measure-preservation premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualNativeKeptFreeReadback

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem selected_component_choice_one_tally
    (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let A := N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    ∀ n n' : N.data.incidence.Atom, n ∈ A → n' ∈ A →
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D n n' →
      N.data.incidence.PrimitivePair N.data.layers n n' →
      ∃ (nativeN nativeN' : F.incidence.Atom) (T : F.incidence.proposition1217Tally),
        (atoms nativeN).val = n ∧ (atoms nativeN').val = n' ∧
        T.start = Finset.univ ∧ 1 ≤ T.goodCount nativeD ∧ T.fourCount = 0 ∧
        T.fortyFourCount = 1 ∧ T.thirtyThreeBCount = 0 ∧
        T.steps.head? = some (Finset.univ, {nativeN, nativeN'}) ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), {point}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point}⟩) := by
  intro A F atoms nativeD point n n' firstIn secondIn strong primitive
  obtain ⟨_nonempty, convex, connected⟩ :=
    q1217_original_layer_component_geometry N.data N.wellFormed layer component
  let nativeN := atoms.symm ⟨n, decide_eq_true firstIn⟩
  let nativeN' := atoms.symm ⟨n', decide_eq_true secondIn⟩
  have firstRead : (atoms nativeN).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  have secondRead : (atoms nativeN').val = n' := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nativeEvidence := q1217_source_primitive_strong_actual_free N.data N.wellFormed
    regular A convex D nativeN nativeN'
    (by change N.data.incidence.definition124IsStronglyDegenerate N.data.layers D
          (atoms nativeN).val (atoms nativeN').val
        rw [firstRead, secondRead]; exact strong)
    (by change N.data.incidence.PrimitivePair N.data.layers (atoms nativeN).val (atoms nativeN').val
        rw [firstRead, secondRead]; exact primitive)
  have forests := trace.exactLayerClusterGraphIsForest_allLayers_target sourceForests
  obtain ⟨T, start, good, four, fortyFour, noB, head⟩ :=
    q1217_actual_free_choice_one_original_tally N.data N.wellFormed forests regular full noTwo
      A convex connected d nativeD nativeN nativeN' nativeEvidence.2 nativeEvidence.1
  refine ⟨nativeN, nativeN', T, firstRead, secondRead, start, good, four, fortyFour, noB, head, ?_⟩
  have operation := q1217_actual_tally_operation (Definition94Variables d F.incidence) T {point}
  simpa only [start] using operation


/-- Read the actual native head and normal tail from the produced counters.
This is the initial native-shape reading in the literal original Run
producer, with the zero Four counter used before any Run is transported. -/
private theorem selected_component_head_and_normal_tail
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.IsFull)
    (T : data.incidence.proposition1217Tally) (n n' : data.incidence.Atom)
    (primitive : data.incidence.PrimitivePair data.layers n n')
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (four : T.fourCount = 0) (one44 : T.fortyFourCount = 1)
    (noB : T.thirtyThreeBCount = 0) :
    data.incidence.PieceIsFortyFour Finset.univ {n, n'} ∧
      ∀ sa ∈ T.steps.tail, data.incidence.PieceIsTwo sa.1 sa.2 ∨
        data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
  let M := data.incidence
  have different : n ≠ n' := by
    intro same
    have reach := M.precedes_of_ovParent wf.linePathWellFormed primitive.2.1
    rw [same] at reach
    exact wf.parentAcyclic n' reach
  let first : Finset M.Atom × Finset M.Atom := (Finset.univ, {n, n'})
  have split : T.steps = first :: T.steps.tail := by
    cases recorded : T.steps with
    | nil => simp only [recorded, List.head?_nil, reduceCtorEq] at head
    | cons sa rest =>
        have equal : sa = first := by
          simpa only [recorded, List.head?_cons, Option.some.injEq, first] using head
        simp only [List.tail_cons, equal]
  have firstMember : first ∈ T.steps := by rw [split]; exact List.mem_cons_self
  have degree (a : M.Atom) (member : a ∈ ({n, n'} : Finset M.Atom)) :
      M.pieceDegree Finset.univ {n, n'} a = 4 := by
    rw [M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular member,
      M.degreeIn_univ_eq_degree wf.linePathWellFormed wf.parentAcyclic]
    exact (M.forall_degree_eq_four_iff_isFull wf.linePathWellFormed
      wf.parentAcyclic wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts).mpr full a
  have headShape : M.PieceIsFortyFour Finset.univ {n, n'} := by
    rcases T.elementary first firstMember with two | three | single | pair | bad
    · have count := M.card_eq_one_of_pieceIsTwo two
      change ({n, n'} : Finset M.Atom).card = 1 at count
      rw [Finset.card_pair different] at count
      omega
    · have count := M.card_eq_one_of_pieceIsThree three
      change ({n, n'} : Finset M.Atom).card = 1 at count
      rw [Finset.card_pair different] at count
      omega
    · have count := M.card_eq_one_of_pieceIsFour single
      change ({n, n'} : Finset M.Atom).card = 1 at count
      rw [Finset.card_pair different] at count
      omega
    · have degreeThree := M.pieceDegree_eq_three_of_pieceIsThirtyThree pair n
        (by change n ∈ ({n, n'} : Finset M.Atom); simp)
      have degreeFour := degree n (by simp)
      change M.pieceDegree Finset.univ {n, n'} n = 3 at degreeThree
      omega
    · exact bad
  have tailCount : T.steps.tail.countP
      (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 1 at one44
    rw [split, List.countP_cons] at one44
    simp only [first, headShape, decide_true, ite_true] at one44
    omega
  have noFour : T.steps.countP (fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0 := four
  refine ⟨headShape, ?_⟩
  intro sa member
  have allMember : sa ∈ T.steps := by rw [split]; exact List.mem_cons_of_mem _ member
  rcases T.elementary sa allMember with two | three | single | pair | bad
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact ((List.countP_eq_zero.mp noFour sa allMember) (decide_eq_true single)).elim
  · apply Or.inr ∘ Or.inr
    by_contra notA
    exact (List.countP_eq_zero.mp noB sa allMember) (decide_eq_true ⟨pair, notA⟩)
  · exact ((List.countP_eq_zero.mp tailCount sa member) (decide_eq_true bad)).elim

/-- Supply the SAME actual layer component and SAME chosen pair to the
normal-tail consumers. No tally, normal-shape or source-law conclusion is
assumed; the only physical point is the original strong-pair input used by
Choice1's geometric construction. Uniform certificates remain independent
whole-cell inputs of the subsequent physical consumer. -/
theorem q1217_actual_choice_one_selected_component_normal_tally
    (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let A := N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    ∀ (n n' : N.data.incidence.Atom) (firstIn : n ∈ A) (secondIn : n' ∈ A),
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D n n' →
      N.data.incidence.PrimitivePair N.data.layers n n' →
      let nativeN := atoms.symm ⟨n, decide_eq_true firstIn⟩
      let nativeN' := atoms.symm ⟨n', decide_eq_true secondIn⟩
      F.incidence.IsRegular ∧ F.IsFull ∧ F.incidence.NoTwoOvSegments ∧
        (atoms nativeN).val = n ∧ (atoms nativeN').val = n' ∧
        F.incidence.PrimitivePair F.layers nativeN nativeN' ∧
        (∀ state : Definition73AllEdgeRealAssociatedVariables d N.data.incidence,
          freeReader N.data N.wellFormed A d state =
            generalCutOutputState N.data N.wellFormed A true
              (generalCutOriginalState N.wellFormed.linePathWellFormed
                N.wellFormed.parentAcyclic A state)) ∧
        ∃ T : F.incidence.proposition1217Tally,
          T.start = Finset.univ ∧
          T.steps.head? = some (Finset.univ, {nativeN, nativeN'}) ∧
          F.incidence.PieceIsFortyFour Finset.univ {nativeN, nativeN'} ∧
          T.fourCount = 0 ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 1 ∧
          ∀ sa ∈ T.steps.tail, F.incidence.PieceIsTwo sa.1 sa.2 ∨
            F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
  classical
  intro A F atoms n n' firstIn secondIn strong primitive nativeN nativeN'
  have firstRead : (atoms nativeN).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  have secondRead : (atoms nativeN').val = n' := congrArg Subtype.val (atoms.apply_symm_apply _)
  obtain ⟨_nonempty, convex, _connected⟩ :=
    q1217_original_layer_component_geometry N.data N.wellFormed layer component
  have nativePrimitive : F.incidence.PrimitivePair F.layers nativeN nativeN' :=
    (q1217_source_primitive_strong_actual_free N.data N.wellFormed regular A convex D
      nativeN nativeN'
      (by change N.data.incidence.definition124IsStronglyDegenerate N.data.layers D
            (atoms nativeN).val (atoms nativeN').val
          rw [firstRead, secondRead]; exact strong)
      (by change N.data.incidence.PrimitivePair N.data.layers (atoms nativeN).val (atoms nativeN').val
          rw [firstRead, secondRead]; exact primitive)).2
  obtain ⟨a, b, T, first, second, start, _good, four, one44, noB, head, _operation⟩ :=
    selected_component_choice_one_tally M N sourceForests trace layer component
      regular full noTwo D n n' firstIn secondIn strong primitive
  have firstEq : a = nativeN := atoms.injective (Subtype.ext (first.trans firstRead.symm))
  have secondEq : b = nativeN' := atoms.injective (Subtype.ext (second.trans secondRead.symm))
  rw [firstEq, secondEq] at head
  have nativeRegular := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have nativeFull := ActualGeneralFreeFullness.generalCutOutput_free_isFull N.data N.wellFormed A full
  have nativeNoTwo := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  obtain ⟨headShape, normal⟩ := selected_component_head_and_normal_tail F
    (generalCutOutputData_wellFormed N.data N.wellFormed A true) nativeRegular nativeFull
    T nativeN nativeN' nativePrimitive head four one44 noB
  exact ⟨nativeRegular, nativeFull, nativeNoTwo, firstRead, secondRead, nativePrimitive,
    fun _state => rfl, T, start, head, headShape, four, noB, one44, normal⟩

end
end Boltzmann.HardSphere
