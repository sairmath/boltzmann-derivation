module

public import Boltzmann.Estimates.Prop1217SelectedOriginalGoodRebase
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun
public import Boltzmann.Molecule.Section14GoodCountConcatenation

/-!
# Contextual Choice3 credit in one original SELECT Run

Rebase each supplied original part Run after the already processed parts,
then append that same Run to the chronological record. Terminal SELECT
isolation retains its normal shapes and contextual credit. The contextual
good count of the final component list is at least the sum of the actual
part counts; its Four counter is exactly the sum of the actual part costs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem selected_goodCount_append
    {M : RawIncidence} {d : ℕ} (ctx : GoodnessContext d M)
    (first second : M.CutMolecule) :
    ctx.goodCount first + ctx.goodCount second ≤ ctx.goodCount (first ++ second) :=
  section14_goodCount_append ctx first second

private theorem selected_rebased_component_normal
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {A : Finset M.Atom} (part : A ∈ G)
    {D : Finset M.Atom} (removed : D ⊆ (G.erase A).biUnion id)
    (Q : M.proposition1217Run) (start : Q.start = S)
    (cuts : ∀ sa ∈ Q.steps, sa.2 ⊆ A)
    (normal : ∀ sa ∈ Q.steps,
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf M sa.1).piece sa.2).IsThirtyThreeA) :
    ∀ sa ∈ Q.steps,
      ((CutComponent.remainderOf M (sa.1 \ D)).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf M (sa.1 \ D)).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf M (sa.1 \ D)).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf M (sa.1 \ D)).piece sa.2).IsThirtyThreeA := by
  intro sa member
  have inside : sa.1 ⊆ S := by
    simpa only [start] using
      proposition1217_state_subset_of_mem Q.chain Q.piece_subset Q.head member
  have equiv : ((CutComponent.remainderOf M sa.1).piece sa.2).Equiv
      ((CutComponent.remainderOf M (sa.1 \ D)).piece sa.2) := by
    refine ⟨rfl, ?_⟩
    intro p owned
    change (¬ M.SegmentIntact sa.1 (M.portEdge p) ↔
      ¬ M.SegmentIntact (sa.1 \ D) (M.portEdge p))
    exact not_congr (p1218_selectTerminal_otherParts_port_isolation
      path family terminal part inside removed (cuts sa member owned)).1.symm
  rcases normal sa member with two | three | four | pairA
  · exact Or.inl (equiv.isTwo_iff.mp two)
  · exact Or.inr (Or.inl (equiv.isThree_iff.mp three))
  · exact Or.inr (Or.inr (Or.inl (equiv.isFour_iff.mp four)))
  · exact Or.inr (Or.inr (Or.inr (equiv.isThirtyThreeA_iff.mp pairA)))

/-- Assemble the whole actual SELECT family from its supplied original
normal part Runs. The same final Run carries the exact summed Four counter
and at least the sum of the part component lists' contextual good counts. -/
theorem q1217_selected_original_choice_three_assembly
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {S H : Finset M.Atom} {G : Finset (Finset M.Atom)}
    (family : M.proposition1218StageThreeSelectFamily S H G)
    (terminal : M.proposition1218StageThreeSelectTerminal S H G)
    {d : ℕ} (ctx : GoodnessContext d M)
    (Q : Finset M.Atom → M.proposition1217Run)
    (f g : Finset M.Atom → ℕ)
    (parts : ∀ A ∈ G,
      (Q A).start = S ∧ (Q A).remaining = S \ A ∧
      f A = (Q A).fourCount ∧
      g A = ctx.goodCount ((Q A).steps.map
        (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)) ∧
      (∀ sa ∈ (Q A).steps, sa.2 ⊆ A) ∧
      (∀ sa ∈ (Q A).steps, M.PieceIsTwo sa.1 sa.2 ∨
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ (Q A).steps,
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsTwo ∨
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsThree ∨
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsFour ∨
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsThirtyThreeA)) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining = S \ G.biUnion id ∧
      R.fourCount = G.sum f ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ G.biUnion id) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ R.steps,
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsTwo ∨
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsThree ∨
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsFour ∨
        ((CutComponent.remainderOf M sa.1).piece sa.2).IsThirtyThreeA) ∧
      G.sum g ≤ ctx.goodCount (R.steps.map
        (fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)) := by
  classical
  let piece := fun sa : Finset M.Atom × Finset M.Atom =>
    (CutComponent.remainderOf M sa.1).piece sa.2
  have assemble (K : Finset (Finset M.Atom)) : K ⊆ G →
      ∃ R : M.proposition1217Run,
        R.start = S ∧ R.remaining = S \ K.biUnion id ∧ R.fourCount = K.sum f ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ K.biUnion id) ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
          M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
          M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps, (piece sa).IsTwo ∨ (piece sa).IsThree ∨
          (piece sa).IsFour ∨ (piece sa).IsThirtyThreeA) ∧
        K.sum g ≤ ctx.goodCount (R.steps.map piece) := by
    induction K using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨M.p1218_emptyRun S, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [p1218_emptyRun, proposition1217Run.remaining, proposition1217Remaining]
        · simp [p1218_emptyRun, proposition1217Run.fourCount]
        · intro sa member
          simp only [p1218_emptyRun, List.not_mem_nil] at member
        · intro sa member
          simp only [p1218_emptyRun, List.not_mem_nil] at member
        · intro sa member
          simp only [p1218_emptyRun, List.not_mem_nil] at member
        · simp
    | @insert A K fresh ih =>
        intro inside
        have part : A ∈ G := inside (Finset.mem_insert_self A K)
        have restInside : K ⊆ G := fun _ member => inside (Finset.mem_insert_of_mem member)
        obtain ⟨P, pStart, pEnd, pFour, pCuts, pRaw, pNormal, pCredit⟩ := ih restInside
        have removed : K.biUnion id ⊆ (G.erase A).biUnion id := by
          intro a member
          obtain ⟨B, inK, inB⟩ := Finset.mem_biUnion.mp member
          have different : B ≠ A := fun same => fresh (same ▸ inK)
          exact Finset.mem_biUnion.mpr
            ⟨B, Finset.mem_erase.mpr ⟨different, restInside inK⟩, inB⟩
        obtain ⟨qStart, qEnd, fRead, gRead, qCuts, qRaw, qNormal⟩ := parts A part
        obtain ⟨Q', start', end', steps', four', _sameIndex, credit'⟩ :=
          q1217_selected_original_run_good_rebase path family terminal part removed
            (Q A) qStart qEnd qCuts qNormal ctx
        obtain ⟨_other, _otherStart, _otherEnd, _otherSteps, _otherFour, rawReader⟩ :=
          p1218_selectTerminal_original_run_rebase path family terminal part removed
            (Q A) qStart qEnd
        have normalReader := selected_rebased_component_normal path family terminal
          part removed (Q A) qStart qCuts qNormal
        have qCredit : g A ≤ ctx.goodCount (Q'.steps.map piece) := by
          simpa only [gRead, piece] using credit'
        have middle : Q'.start = P.remaining := start'.trans pEnd.symm
        refine ⟨P.appendRun Q' middle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (P.appendRun_start Q' middle).trans pStart
        · rw [P.appendRun_remaining Q' middle, end', Finset.biUnion_insert]
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        · rw [P.appendRun_fourCount Q' middle, pFour, four', ← fRead,
            Finset.sum_insert fresh, Nat.add_comm]
        · intro sa member
          change sa ∈ P.steps ++ Q'.steps at member
          rw [Finset.biUnion_insert]
          rcases List.mem_append.mp member with old | rebased
          · exact fun a cut => Finset.mem_union_right A (pCuts sa old cut)
          · rw [steps'] at rebased
            obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp rebased
            exact fun a cut => Finset.mem_union_left _ (qCuts old oldMember cut)
        · intro sa member
          change sa ∈ P.steps ++ Q'.steps at member
          rcases List.mem_append.mp member with old | rebased
          · exact pRaw sa old
          · rw [steps'] at rebased
            obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp rebased
            exact (rawReader old oldMember).mpr (qRaw old oldMember)
        · intro sa member
          change sa ∈ P.steps ++ Q'.steps at member
          rcases List.mem_append.mp member with old | rebased
          · exact pNormal sa old
          · rw [steps'] at rebased
            obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp rebased
            exact normalReader old oldMember
        · rw [Finset.sum_insert fresh, Nat.add_comm]
          change K.sum g + g A ≤ ctx.goodCount ((P.steps ++ Q'.steps).map piece)
          rw [List.map_append]
          exact (Nat.add_le_add pCredit qCredit).trans
            (selected_goodCount_append ctx (P.steps.map piece) (Q'.steps.map piece))
  exact assemble G (Finset.Subset.refl G)

end Boltzmann.HardSphere
