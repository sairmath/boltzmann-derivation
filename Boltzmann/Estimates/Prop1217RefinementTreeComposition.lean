module

public import Boltzmann.Estimates.Prop1217ActualHistoryRefinement

/-!
# Joining the actual finite Lemma 12.6 continuations

This is the branch composition needed to run the actual two-subcase local
refinement repeatedly. The same cuts and support cells are retained.
No cutting conclusion or analytic estimate is an input to these identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {V : Type}

/-- Attach the chosen next refinement to each actual history leaf. -/
def q1217RefinementTreeCompose : (t : OperationTree M V) →
    (t.Branch → OperationTree M V) → OperationTree M V
  | .leaf, next => next .leaf
  | .cut i A t, next => .cut i A (q1217RefinementTreeCompose t (fun b => next (.cut b)))
  | .split n cells t, next => .split n cells
      (fun j => q1217RefinementTreeCompose (t j) (fun b => next (.split j b)))

/-- Keep both actual branch choices when histories are joined. -/
def q1217RefinementBranchCompose : {t : OperationTree M V} →
    (next : t.Branch → OperationTree M V) → (b : t.Branch) →
      (next b).Branch → (q1217RefinementTreeCompose t next).Branch
  | .leaf, _, .leaf, c => c
  | .cut _ _ _, next, .cut b, c =>
      .cut (q1217RefinementBranchCompose (fun b => next (.cut b)) b c)
  | .split _ _ _, next, .split j b, c =>
      .split j (q1217RefinementBranchCompose (fun b => next (.split j b)) b c)

/-- Joined branch execution uses exactly the original intermediate state. -/
theorem q1217_refinement_branch_compose_run :
    ∀ {t : OperationTree M V} (next : t.Branch → OperationTree M V)
      (b : t.Branch) (c : (next b).Branch) (s : OperationTree.State M V),
      (q1217RefinementBranchCompose next b c).run s = c.run (b.run s)
  | .leaf, _, .leaf, _, _ => rfl
  | .cut _ _ _, next, .cut b, c, _s =>
      q1217_refinement_branch_compose_run (fun b => next (.cut b)) b c _
  | .split _ _ _, next, .split j b, c, _s =>
      q1217_refinement_branch_compose_run (fun b => next (.split j b)) b c _

/-- Legality at the original state and the actual intermediate state is
precisely legality of the joined branch. -/
theorem q1217_refinement_branch_compose_legal :
    ∀ {t : OperationTree M V} (next : t.Branch → OperationTree M V)
      (b : t.Branch) (c : (next b).Branch) (s : OperationTree.State M V),
      (q1217RefinementBranchCompose next b c).Legal s ↔
        b.Legal s ∧ c.Legal (b.run s)
  | .leaf, _, .leaf, _, _ => by
      simp only [q1217RefinementBranchCompose,
        OperationTree.Branch.Legal, OperationTree.Branch.run, true_and]
      rfl
  | .cut _ _ _, next, .cut b, c, s => by
      change (_ ∧ (q1217RefinementBranchCompose (fun b => next (.cut b)) b c).Legal _) ↔ _
      rw [q1217_refinement_branch_compose_legal]
      exact and_assoc.symm
  | .split _ _ _, next, .split j b, c, s => by
      change (_ ∧ (q1217RefinementBranchCompose (fun b => next (.split j b)) b c).Legal _) ↔ _
      rw [q1217_refinement_branch_compose_legal]
      exact and_assoc.symm

/-- Every output branch decodes to its literal earlier and later choices. -/
theorem q1217_refinement_tree_compose_decode :
    ∀ (t : OperationTree M V) (next : t.Branch → OperationTree M V)
      (branch : (q1217RefinementTreeCompose t next).Branch) (s : OperationTree.State M V),
      ∃ b : t.Branch, ∃ c : (next b).Branch,
        branch.run s = c.run (b.run s) ∧
        (branch.Legal s ↔ b.Legal s ∧ c.Legal (b.run s))
  | .leaf, _, branch, _ => ⟨.leaf, branch, rfl, by
      simp only [OperationTree.Branch.run, OperationTree.Branch.Legal, true_and]
      rfl⟩
  | .cut i A t, next, .cut branch, s => by
      obtain ⟨b, c, same, legal⟩ := q1217_refinement_tree_compose_decode t
        (fun b => next (.cut b)) branch ⟨s.molecule.cutAt i A, s.restriction⟩
      refine ⟨.cut b, c, same, ?_⟩
      change (_ ∧ branch.Legal _) ↔ (_ ∧ b.Legal _) ∧ _
      rw [legal]
      exact and_assoc.symm
  | .split _ cells t, next, .split j branch, s => by
      obtain ⟨b, c, same, legal⟩ := q1217_refinement_tree_compose_decode (t j)
        (fun b => next (.split j b)) branch ⟨s.molecule, s.restriction ∩ cells j⟩
      refine ⟨.split j b, c, same, ?_⟩
      change (_ ∧ branch.Legal _) ↔ (_ ∧ b.Legal _) ∧ _
      rw [legal]
      exact and_assoc.symm

/-- The actual leaf count multiplies by at most the common continuation
bound; no new support split is inserted by composition. -/
theorem q1217_refinement_tree_compose_subCases :
    ∀ (t : OperationTree M V) (next : t.Branch → OperationTree M V) (bound : ℕ),
      (∀ b, (next b).subCases ≤ bound) →
      (q1217RefinementTreeCompose t next).subCases ≤ t.subCases * bound
  | .leaf, next, bound, h => by
      simpa only [q1217RefinementTreeCompose, OperationTree.subCases, one_mul] using h .leaf
  | .cut _ _ t, next, bound, h =>
      q1217_refinement_tree_compose_subCases t (fun b => next (.cut b)) bound (fun b => h (.cut b))
  | .split n cells t, next, bound, h => by
      change (∑ j : Fin n,
        (q1217RefinementTreeCompose (t j) (fun b => next (.split j b))).subCases) ≤
          (∑ j : Fin n, (t j).subCases) * bound
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => q1217_refinement_tree_compose_subCases
        (t j) (fun b => next (.split j b)) bound (fun b => h (.split j b)))

end Boltzmann.HardSphere
