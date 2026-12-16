module

public import Boltzmann.Molecule.Section14OriginalTreeClassSum

/-! # Equation (14.18): the empty input and positive-order original tree classes -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- Order zero is exactly the single input branch. Positive orders are
exactly the original Definition 3.3 tree classes. -/
def Section14TreeTermClass : ℕ → Type
  | 0 => Unit
  | n + 1 => Section14DescendantTreeClass (n + 1)

/-- The original optional branch classes having one prescribed order. -/
abbrev Section14TreeBranchOrderFiber (n : ℕ) :=
  {branch : Section14TreeBranchClass // section14TreeBranchOrder branch = n}

/-- The input/tree terms biject with the original optional branch classes
of the same order; the impossible occupied order-zero case is eliminated
using the original nonempty-atom requirement. -/
def section14TreeTermBranchEquiv (n : ℕ) : Section14TreeTermClass n ≃ Section14TreeBranchOrderFiber n := by
  cases n with
  | zero =>
      apply Equiv.ofBijective (fun _ : Unit => (⟨none, rfl⟩ : Section14TreeBranchOrderFiber 0))
      constructor
      · intro first second _; exact Subsingleton.elim first second
      · rintro ⟨branch, order⟩
        cases branch with
        | none => exact ⟨(), rfl⟩
        | some branch =>
            obtain ⟨n, treeClass⟩ := branch
            change n = 0 at order
            subst n
            exact False.elim (section14DescendantTreeClass_zero_empty.false treeClass)
  | succ n =>
      apply Equiv.ofBijective (fun treeClass : Section14DescendantTreeClass (n + 1) =>
        (⟨some ⟨n + 1, treeClass⟩, rfl⟩ : Section14TreeBranchOrderFiber (n + 1)))
      constructor
      · intro first second equal
        exact eq_of_heq (Sigma.mk.inj (Option.some.inj (congrArg Subtype.val equal))).2
      · rintro ⟨branch, order⟩
        cases branch with
        | none => cases order
        | some branch =>
            obtain ⟨k, treeClass⟩ := branch
            change k = n + 1 at order
            subst k
            exact ⟨treeClass, rfl⟩

/-- Every fixed-order term family is finite, including the singleton input. -/
theorem section14TreeTermClass_finite (n : ℕ) : Finite (Section14TreeTermClass n) := by
  cases n with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ n => exact section14DescendantTreeClass_finite (n + 1)

/-- Each original fixed-order branch fiber is finite. -/
theorem section14TreeBranchOrderFiber_finite (n : ℕ) : Finite (Section14TreeBranchOrderFiber n) := by
  letI := section14TreeTermClass_finite n
  exact Finite.of_equiv (Section14TreeTermClass n) (section14TreeTermBranchEquiv n)

end
end Boltzmann.Molecule
