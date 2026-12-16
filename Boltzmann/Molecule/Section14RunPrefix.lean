module

public import Boltzmann.Molecule.Section14RunFreeReference

/-!
# The literal prefix before a replayed first pair

Restrict the existing original run to its given prefix. The run's chain
and head identify its exact remaining state with the following pair's
state; no new cutting execution is selected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

private theorem prefix_remaining (M : RawIncidence)
    (pre : List (Finset M.Atom × Finset M.Atom))
    (entry : Finset M.Atom × Finset M.Atom) (post : List (Finset M.Atom × Finset M.Atom)) :
    ∀ start : Finset M.Atom,
      (pre ++ entry :: post).IsChain (fun a b => b.1 = a.1 \ a.2) →
      (∀ first ∈ (pre ++ entry :: post).head?, first.1 = start) →
        M.proposition1217Remaining start pre = entry.1 := by
  induction pre with
  | nil =>
      intro start _ head
      exact (head entry (by simp)).symm
  | cons first pre ih =>
      intro start chain head
      have firstState := head first (by simp)
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      rw [← firstState]
      exact ih (first.1 \ first.2) tail link

/-- The specified prefix of the same original run ends at the following
entry's actual remaining state. -/
theorem section14_run_prefix (M : RawIncidence) (R : M.proposition1217Run)
    (pre : List (Finset M.Atom × Finset M.Atom))
    (entry : Finset M.Atom × Finset M.Atom) (post : List (Finset M.Atom × Finset M.Atom))
    (record : R.steps = pre ++ entry :: post) :
    ∃ P : M.proposition1217Run, P.start = R.start ∧ P.steps = pre ∧ P.remaining = entry.1 := by
  have included : ∀ item ∈ pre, item ∈ R.steps := by
    intro item member
    rw [record]; exact List.mem_append_left _ member
  have chain : pre.IsChain (fun a b => b.1 = a.1 \ a.2) := by
    have original := R.chain
    rw [record] at original
    exact original.left_of_append
  have head : ∀ item ∈ pre.head?, item.1 = R.start := by
    intro item member
    apply R.head item
    rw [record, List.head?_append, member]
    rfl
  let P : M.proposition1217Run :=
    ⟨R.start, pre, fun item member => R.piece_subset item (included item member),
      fun item member => R.elementary item (included item member), chain, head⟩
  refine ⟨P, rfl, rfl, ?_⟩
  exact prefix_remaining M pre entry post R.start (record ▸ R.chain) (record ▸ R.head)

end
end Boltzmann.Molecule.RawIncidence
