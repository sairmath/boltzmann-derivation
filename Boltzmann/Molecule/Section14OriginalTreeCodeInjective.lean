module

public import Boltzmann.Molecule.Section14OriginalTreeCode

/-! # Proposition 14.4: the actual original class code is injective -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical _root_.Boltzmann.Combinatorics
noncomputable section

/-- The code of actual original branch classes is injective. Exact code
size recovers the order, and the proved original root/children reconstruction
recovers the original quotient class after recursively recovering its children. -/
theorem section14OriginalTreeCode_injective : Function.Injective section14OriginalTreeCode := by
  suffices all : ∀ order, ∀ branch : Section14TreeBranchClass, section14TreeBranchOrder branch = order →
      ∀ other, section14OriginalTreeCode branch = section14OriginalTreeCode other → branch = other from
    fun branch other equal => all _ branch rfl other equal
  intro order
  induction order using Nat.strong_induction_on with
  | h order ih =>
      intro branch orderEq other equal
      cases branch with
      | none =>
          cases other with
          | none => rfl
          | some other =>
              obtain ⟨n, treeClass⟩ := other
              exact False.elim (section14OriginalTreeCode_none_ne_some treeClass equal)
      | some branch =>
          obtain ⟨n, treeClass⟩ := branch
          cases other with
          | none => exact False.elim (section14OriginalTreeCode_none_ne_some treeClass equal.symm)
          | some other =>
              obtain ⟨m, otherClass⟩ := other
              have size := congrArg PlaneTree.numNodes equal
              simp only [section14OriginalTreeCode_size, section14TreeBranchOrder] at size
              have orders : n = m := by omega
              subst m
              change n = order at orderEq
              subst order
              have parts := (section14OriginalTreeCode_some_eq_iff treeClass otherClass).mp equal
              have first := ih _ (treeClass.out.2.rootBranchClass_order_lt 0)
                (treeClass.out.2.rootBranchClass 0) rfl (otherClass.out.2.rootBranchClass 0) parts.2.1
              have second := ih _ (treeClass.out.2.rootBranchClass_order_lt 1)
                (treeClass.out.2.rootBranchClass 1) rfl (otherClass.out.2.rootBranchClass 1) parts.2.2
              have descriptor : section14TreeClassRootSplit treeClass = section14TreeClassRootSplit otherClass := by
                apply Prod.ext
                · exact parts.1
                · apply Prod.ext
                  · exact first
                  · exact second
              have classes := section14TreeClassRootSplit_injective n descriptor
              cases classes
              rfl

end
end Boltzmann.Molecule
