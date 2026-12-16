module

public import Boltzmann.Molecule.Cutting.Prop133IsolatedContextShapes

/-!
# Literal replay of an isolated run with its untouched context

The same cut pieces and chronology are retained. Each recorded state adds
exactly the fixed disjoint complement. Elementary legality, the terminal
state and Four/33B/44 counters follow from the proved isolated geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

private theorem union_sdiff_context {A X B S : Finset M.Atom}
    (disjoint : Disjoint A X) (inside : B ⊆ A) :
    (S ∪ X) \ B = (S \ B) ∪ X := by
  classical
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  have separate : a ∈ X → a ∉ B := fun context removed =>
    Finset.disjoint_left.mp disjoint (inside removed) context
  tauto

private theorem mapped_count {α β : Type} (steps : List α) (f : α → β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (same : ∀ a ∈ steps, q (f a) ↔ p a) :
    ((steps.map f).countP fun b => decide (q b)) =
      (steps.countP fun a => decide (p a)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro a member
  by_cases hp : p a
  · have hq := (same a member).mpr hp
    simp only [Function.comp_apply, hp, hq, decide_true]
  · have hq : ¬ q (f a) := fun h => hp ((same a member).mp h)
    simp only [Function.comp_apply, hp, hq, decide_false]

/-- Replay an actual run confined to an isolated carrier while retaining
the untouched complement at every chronological state. All cuts are the
same original pieces, with exact elementary output counts. -/
theorem p133_isolated_run_in_context
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {A X : Finset M.Atom} (closed : M.SegmentClosed A) (disjoint : Disjoint A X)
    (R : M.proposition1217Run) (inside : R.start ⊆ A) :
    ∃ P : M.proposition1217Run,
      P.start = R.start ∪ X ∧
      P.steps = R.steps.map (fun sa => (sa.1 ∪ X, sa.2)) ∧
      P.remaining = R.remaining ∪ X ∧ P.fourCount = R.fourCount ∧
      (P.steps.countP fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) =
        (R.steps.countP fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) ∧
      (P.steps.countP fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) =
        (R.steps.countP fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) := by
  classical
  let entry (sa : Finset M.Atom × Finset M.Atom) := (sa.1 ∪ X, sa.2)
  have pieces (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ R.steps) : sa.2 ⊆ A :=
    (R.piece_subset sa member).trans
      ((proposition1217_state_subset_of_mem R.chain R.piece_subset R.head member).trans inside)
  have remaining (steps : List (Finset M.Atom × Finset M.Atom))
      (contained : ∀ sa ∈ steps, sa.2 ⊆ A) (S : Finset M.Atom) :
      M.proposition1217Remaining (S ∪ X) (steps.map entry) =
        M.proposition1217Remaining S steps ∪ X := by
    induction steps generalizing S with
    | nil => rfl
    | cons sa rest ih =>
        change M.proposition1217Remaining ((S ∪ X) \ sa.2) (rest.map entry) =
          M.proposition1217Remaining (S \ sa.2) rest ∪ X
        rw [union_sdiff_context disjoint (contained sa List.mem_cons_self)]
        exact ih (fun sb member => contained sb (List.mem_cons_of_mem sa member)) _
  let P : M.proposition1217Run := {
    start := R.start ∪ X
    steps := R.steps.map entry
    piece_subset := by
      intro sa member
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      exact (R.piece_subset old oldMember).trans Finset.subset_union_left
    elementary := by
      intro sa member
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      exact (p133_isolated_context_shapes path acyclic regular closed disjoint
        (pieces old oldMember)).2.2.2.2.mpr (R.elementary old oldMember)
    chain := by
      rw [List.isChain_map]
      apply R.chain.imp_of_mem_imp
      intro sa sb member _ link
      change sb.1 ∪ X = (sa.1 ∪ X) \ sa.2
      rw [link, union_sdiff_context disjoint (pieces sa member)]
    head := by
      intro sa member
      have mapped : (R.steps.map entry).head? = some sa := member
      rw [List.head?_map] at mapped
      obtain ⟨old, oldHead, rfl⟩ := Option.map_eq_some_iff.mp mapped
      exact congrArg (fun S => S ∪ X) (R.head old oldHead) }
  refine ⟨P, rfl, rfl, remaining R.steps pieces R.start, ?_, ?_, ?_⟩
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_isolated_context_shapes path acyclic regular closed disjoint (pieces sa member)).1)
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_isolated_context_shapes path acyclic regular closed disjoint (pieces sa member)).2.2.1)
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_isolated_context_shapes path acyclic regular closed disjoint (pieces sa member)).2.2.2.1)

end Boltzmann.Molecule.RawIncidence
