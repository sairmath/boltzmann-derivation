module

public import Boltzmann.Molecule.Cutting.Prop133ComponentContextShapes

/-!
# Same-list component replay with the other actual components retained

Add the fixed untouched context to every recorded state and keep every
cut set unchanged. Relative intact-segment closure of the actual component
proves elementary legality and exact Four/33A/33B/44 counters. Ambient
segment closure is not assumed for these post-cut components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem union_sdiff_context {A X B V : Finset M.Atom}
    (disjoint : Disjoint A X) (inside : B ⊆ A) : (V ∪ X) \ B = (V \ B) ∪ X := by
  classical
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  have separate : a ∈ X → a ∉ B := fun context removed =>
    Finset.disjoint_left.mp disjoint (inside removed) context
  tauto

private theorem mapped_count {α β : Type} (steps : List α) (f : α → β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (same : ∀ a ∈ steps, q (f a) ↔ p a) :
    ((steps.map f).countP fun b => decide (q b)) = (steps.countP fun a => decide (p a)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro a member
  simpa only [Function.comp_apply, decide_eq_true_eq] using same a member

/-- Replay one actual component's run with an untouched subset of the
other components. Literal states, endpoint and all relevant counts agree. -/
theorem p133_component_run_in_context
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {S X : Finset M.Atom} {a : M.Atom}
    (context : X ⊆ S \ M.proposition1218StageTwoLowerComponent S S a)
    (R : M.proposition1217Run) (inside : R.start ⊆ M.proposition1218StageTwoLowerComponent S S a) :
    ∃ P : M.proposition1217Run,
      P.start = R.start ∪ X ∧ P.steps = R.steps.map (fun sa => (sa.1 ∪ X, sa.2)) ∧
      P.remaining = R.remaining ∪ X ∧ P.fourCount = R.fourCount ∧
      (P.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) =
        (R.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) ∧
      (P.steps.countP fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) =
        (R.steps.countP fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) ∧
      (P.steps.countP fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) =
        (R.steps.countP fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S S a
  let entry (sa : Finset M.Atom × Finset M.Atom) := (sa.1 ∪ X, sa.2)
  have states (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ R.steps) : sa.1 ⊆ C :=
    (proposition1217_state_subset_of_mem R.chain R.piece_subset R.head member).trans inside
  have pieces (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ R.steps) : sa.2 ⊆ C :=
    (R.piece_subset sa member).trans (states sa member)
  have disjoint : Disjoint C X := Finset.disjoint_left.mpr
    (fun _ inC inX => (Finset.mem_sdiff.mp (context inX)).2 inC)
  have remaining (steps : List (Finset M.Atom × Finset M.Atom))
      (contained : ∀ sa ∈ steps, sa.2 ⊆ C) (V : Finset M.Atom) :
      M.proposition1217Remaining (V ∪ X) (steps.map entry) =
        M.proposition1217Remaining V steps ∪ X := by
    induction steps generalizing V with
    | nil => rfl
    | cons sa rest ih =>
        change M.proposition1217Remaining ((V ∪ X) \ sa.2) (rest.map entry) =
          M.proposition1217Remaining (V \ sa.2) rest ∪ X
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
      exact (p133_component_context_shapes path acyclic regular (states old oldMember) context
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
      exact congrArg (fun V => V ∪ X) (R.head old oldHead) }
  refine ⟨P, rfl, rfl, remaining R.steps pieces R.start, ?_, ?_, ?_, ?_⟩
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_component_context_shapes path acyclic regular (states sa member) context (pieces sa member)).1)
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_component_context_shapes path acyclic regular (states sa member) context (pieces sa member)).2.1)
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_component_context_shapes path acyclic regular (states sa member) context (pieces sa member)).2.2.1)
  · exact mapped_count R.steps entry _ _ (fun sa member =>
      (p133_component_context_shapes path acyclic regular (states sa member) context (pieces sa member)).2.2.2.1)

end Boltzmann.Molecule.RawIncidence
