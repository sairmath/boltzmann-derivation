module

public import Boltzmann.Estimates.Prop1217ActualTallyNativeCutTree

/-!
# The same Choice1 head and its actual fixed normal continuation

The complete tally produced by Choice1 is used once. Its first recorded
piece becomes the literal actual FREE pair. The SAME remaining list is
pulled back to the actual FIXED output, where the existing structural
producer constructs its normal cut spine. All complete leaf components,
including every atom-free component, remain in the actual tree.

The head geometry and the three count readings are the outputs of the
actual Choice1 producer; no source equality or analytic budget is an
input. This theorem constructs the tree and its shapes, not a mixed
terminal source identity or an epsilon-normalized rest estimate. Those
remain necessary consumers of this exact tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_free_whole_fortyFour
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (A : Finset data.incidence.Atom)
    (shape : data.incidence.PieceIsFortyFour Finset.univ A) :
    (generalCutOutputData data wf A true).incidence.PieceIsFortyFour
      Finset.univ Finset.univ := by
  let F := generalCutOutputData data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  have injective : Function.Injective decode :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have image : (Finset.univ.image decode : Finset data.incidence.Atom) = A := by
    ext a
    constructor
    · intro member
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
      exact of_decide_eq_true (atoms b).property
    · intro member
      let b := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  obtain ⟨x, y, different, carrier, bond, firstDegree, secondDegree⟩ := shape
  have xMember : x ∈ A := carrier.symm ▸ (by simp)
  have yMember : y ∈ A := carrier.symm ▸ (by simp)
  let a : F.incidence.Atom := atoms.symm ⟨x, decide_eq_true xMember⟩
  let b : F.incidence.Atom := atoms.symm ⟨y, decide_eq_true yMember⟩
  have firstRead : decode a = x := congrArg Subtype.val (atoms.apply_symm_apply _)
  have secondRead : decode b = y := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nativeDifferent : a ≠ b := fun equal =>
    different (firstRead.symm.trans ((congrArg decode equal).trans secondRead))
  have nativeCarrier : (Finset.univ : Finset F.incidence.Atom) = {a, b} := by
    apply Finset.image_injective injective
    rw [image, Finset.image_insert, Finset.image_singleton, firstRead, secondRead]
    exact carrier
  have nativeBond : F.incidence.PieceBondBetween Finset.univ Finset.univ a b := by
    have lifted := (q1217_actual_free_piece_bond_iff data wf A ∅
      (Finset.empty_subset A) Finset.univ a b (Finset.mem_univ _)
      (Finset.mem_univ _) nativeDifferent).mpr
        (by
          change data.incidence.PieceBondBetween (Finset.univ \ ∅)
            (Finset.univ.image decode) (decode a) (decode b)
          rw [Finset.sdiff_empty, image, firstRead, secondRead]
          exact bond)
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] using lifted
  refine ⟨a, b, nativeDifferent, nativeCarrier, nativeBond, ?_, ?_⟩
  · have degree := q1217_actual_native_free_whole_degree data wf regular A a
    change F.incidence.pieceDegree Finset.univ Finset.univ a =
      data.incidence.pieceDegree Finset.univ A (decode a) at degree
    rw [firstRead] at degree
    exact degree.trans firstDegree
  · have degree := q1217_actual_native_free_whole_degree data wf regular A b
    change F.incidence.pieceDegree Finset.univ Finset.univ b =
      data.incidence.pieceDegree Finset.univ A (decode b) at degree
    rw [secondRead] at degree
    exact degree.trans secondDegree

/-- The actual Choice1 tally constructs its SAME free head and fixed normal
tail tree. The fixed tally decodes to exactly the original tail; its zero
Four reading and normal shapes are derived, and the actual spine equality
retains all empty terminal components. No normalized rest bound is claimed. -/
theorem q1217_actual_choice_one_normal_rest_tree
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (T : data.incidence.proposition1217Tally)
    (start : T.start = Finset.univ) (n n' : data.incidence.Atom)
    (head : T.steps.head? = some (Finset.univ, {n, n'}))
    (headShape : data.incidence.PieceIsFortyFour Finset.univ {n, n'})
    (four : T.fourCount = 0) (noB : T.thirtyThreeBCount = 0)
    (one44 : T.fortyFourCount = 1) :
    let A : Finset data.incidence.Atom := {n, n'}
    let free := generalCutOutputData data wf A true
    let fixed := generalCutOutputData data wf A false
    let fixedWf := generalCutOutputData_wellFormed data wf A false
    let atoms := generalCutOutputAtomEquiv data wf A false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let lift := fun B : Finset data.incidence.Atom =>
      Finset.univ.filter (fun a : fixed.incidence.Atom => decode a ∈ B)
    ∃ tail : data.incidence.proposition1217Tally,
      ∃ native : fixed.incidence.proposition1217Tally,
        tail.start = Aᶜ ∧ tail.steps = T.steps.tail ∧
        T.steps = (Finset.univ, A) :: tail.steps ∧
        native.start = Finset.univ ∧
        native.steps = tail.steps.map (fun sa => (lift sa.1, lift sa.2)) ∧
        native.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) = T.steps.tail ∧
        native.fourCount = 0 ∧ native.thirtyThreeBCount = 0 ∧ native.fortyFourCount = 0 ∧
        (∀ sa ∈ native.steps, fixed.incidence.PieceIsTwo sa.1 sa.2 ∨
          fixed.incidence.PieceIsThree sa.1 sa.2 ∨ fixed.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        free.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
        q1217ActualAllowedNativeLeaves
          (q1217ActualNativeCutSpine fixed fixedWf (native.steps.map Prod.snd)) ∧
        q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd) =
          ActualProfileCutTree.CutTree.cut A
            (.leaf free (generalCutOutputData_wellFormed data wf A true))
            (q1217ActualNativeCutSpine fixed fixedWf (native.steps.map Prod.snd)) := by
  intro A free fixed fixedWf atoms decode lift
  let first : Finset data.incidence.Atom × Finset data.incidence.Atom := (Finset.univ, A)
  have split : T.steps = first :: T.steps.tail := by
    cases recorded : T.steps with
    | nil => simp only [recorded, List.head?_nil, reduceCtorEq] at head
    | cons sa rest =>
      have same : sa = first := by
        simpa only [recorded, List.head?_cons, Option.some.injEq, first, A] using head
      simp only [List.tail_cons, same]
  have chain : (first :: T.steps.tail).IsChain (fun a b => b.1 = a.1 \ a.2) := by
    rw [← split]
    exact T.chain
  have allMember (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ T.steps.tail) : sa ∈ T.steps := by
    rw [split]
    exact List.mem_cons_of_mem _ member
  have tail44 : T.steps.tail.countP
      (fun sa => decide (data.incidence.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    change T.steps.countP (fun sa => decide (data.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 at one44
    rw [split, List.countP_cons] at one44
    simp only [first, A, headShape, decide_true, ite_true] at one44
    omega
  have noFour (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ T.steps.tail) : ¬ data.incidence.PieceIsFour sa.1 sa.2 := by
    change T.steps.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2)) = 0 at four
    intro shape
    exact (List.countP_eq_zero.mp four sa (allMember sa member)) (decide_eq_true shape)
  have normal (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ T.steps.tail) : data.incidence.PieceIsTwo sa.1 sa.2 ∨
        data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    rcases T.elementary sa (allMember sa member) with two | three | single | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact (noFour sa member single).elim
    · apply Or.inr ∘ Or.inr
      by_contra notA
      exact (List.countP_eq_zero.mp noB sa (allMember sa member)) (decide_eq_true ⟨pair, notA⟩)
    · exact ((List.countP_eq_zero.mp tail44 sa member) (decide_eq_true bad)).elim
  let tail : data.incidence.proposition1217Tally :=
    { start := Aᶜ
      steps := T.steps.tail
      piece_subset := fun sa member => T.piece_subset sa (allMember sa member)
      elementary := fun sa member => T.elementary sa (allMember sa member)
      chain := (List.isChain_cons.mp chain).2
      head := by
        intro sa member
        have next := (List.isChain_cons.mp chain).1 sa member
        simpa only [first, Finset.compl_eq_univ_sdiff] using next
      complete := by
        have complete := T.complete
        rw [start, split] at complete
        change data.incidence.proposition1217Remaining (Finset.univ \ A) T.steps.tail = ∅ at complete
        simpa only [Finset.compl_eq_univ_sdiff] using complete }
  have tailShapes : ∀ sa ∈ tail.steps,
      data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases normal sa member with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  have tailFour : tail.fourCount = 0 := by
    change tail.steps.countP (fun sa => decide (data.incidence.PieceIsFour sa.1 sa.2)) = 0
    exact List.countP_eq_zero.mpr fun sa member accepted => noFour sa member (of_decide_eq_true accepted)
  have output := q1217_original_tally_actual_fixed data wf regular Aᶜ tail rfl tailShapes
  dsimp only at output
  rw [compl_compl A] at output
  obtain ⟨native, nativeStart, nativeSteps, nativeDecode, nativeFour, nativeNoB, nativeNo44,
    nativeShapes⟩ := output
  have zeroFour : native.fourCount = 0 := nativeFour.trans tailFour
  have nativeNormal : ∀ sa ∈ native.steps, fixed.incidence.PieceIsTwo sa.1 sa.2 ∨
      fixed.incidence.PieceIsThree sa.1 sa.2 ∨ fixed.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases nativeShapes sa member with two | three | single | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · change native.steps.countP (fun sa => decide (fixed.incidence.PieceIsFour sa.1 sa.2)) = 0 at zeroFour
      exact ((List.countP_eq_zero.mp zeroFour sa member) (decide_eq_true single)).elim
    · exact Or.inr (Or.inr pair)
  have allowed := q1217_actual_tally_native_cut_tree fixed fixedWf
    (generalCutOutputData_isRegular data wf A regular false) native nativeStart nativeShapes
  have nativeCuts : native.steps.map Prod.snd =
      (tail.steps.map Prod.snd).map (fun B => lift B) := by
    rw [nativeSteps, List.map_map, List.map_map]
    rfl
  refine ⟨tail, native, rfl, rfl, split, nativeStart, nativeSteps, nativeDecode,
    zeroFour, nativeNoB, nativeNo44, nativeNormal,
    actual_free_whole_fortyFour data wf regular A headShape, allowed, ?_⟩
  rw [split, List.map_cons, q1217ActualNativeCutSpine, nativeCuts]

end

end Boltzmann.HardSphere
