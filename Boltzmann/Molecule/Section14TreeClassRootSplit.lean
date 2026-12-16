module

public import Boltzmann.Molecule.Section14TreeRootPresentation

/-! # Proposition 14.4: actual ordered child classes of the original tree

The zero-order branch is the explicit empty branch. Every occupied branch
is the actual descendant molecule with the paper's fixed-root convention.
The order identity and strict reduction are proved on these original
classes. Injectivity of the root/children data is not assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- A branch is either the zero-order input or an actual positive-order
original tree class. -/
abbrev Section14TreeBranchClass := Option (Σ n : ℕ, Section14DescendantTreeClass n)

/-- The actual order carried by a branch, with zero for the input leaf. -/
def section14TreeBranchOrder : Section14TreeBranchClass → ℕ
  | none => 0
  | some branch => branch.1

namespace Section14DescendantTree

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

/-- The two branches in the intrinsic order determined by the root top
end. Occupied branches use the existing original child quotient class. -/
def rootBranchClass (slot : Fin 2) : Section14TreeBranchClass :=
  match occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none => none
  | some child => some ⟨(M.data.incidence.descendantsOf child).card,
      tree.childClass (R) child
        (M.data.incidence.portEdge (if slot = 0 then tree.rootPresentation.bottomFirst
          else tree.rootPresentation.bottomSecond))
        ((M.section14OriginalChildAtSlot_some_iff (R) tree.rootPresentation slot child).mp occupied)⟩

/-- The branch class carries exactly the original descendant atom count. -/
theorem rootBranchClass_order (slot : Fin 2) :
    section14TreeBranchOrder (tree.rootBranchClass slot) =
      (M.section14OriginalChildDescendants (R) tree.rootPresentation slot).card := by
  unfold rootBranchClass
  split <;> simp_all only [section14TreeBranchOrder,
    LabeledMolecule.section14OriginalChildDescendants, Finset.card_empty]

/-- The class data satisfy the actual root/two-child order identity. -/
theorem rootBranchClass_order_sum :
    n = 1 + section14TreeBranchOrder (tree.rootBranchClass 0) +
      section14TreeBranchOrder (tree.rootBranchClass 1) := by
  rw [tree.rootBranchClass_order, tree.rootBranchClass_order]
  exact tree.atomCount.symm.trans
    (M.section14_original_binary_root_split (R) tree.allDescendants tree.rhoZero tree.rootPresentation).2.2

/-- Both actual branches have strictly smaller order than the original
tree, including absent branches. -/
theorem rootBranchClass_order_lt (slot : Fin 2) :
    section14TreeBranchOrder (tree.rootBranchClass slot) < n := by
  have total := tree.rootBranchClass_order_sum
  fin_cases slot
  · change section14TreeBranchOrder (tree.rootBranchClass 0) < n
    omega
  · change section14TreeBranchOrder (tree.rootBranchClass 1) < n
    omega

/-- The original root kind and its actual two child classes, without
adding a mark to the Definition 3.3 quotient relation. -/
def rootSplit : AtomKind × Section14TreeBranchClass × Section14TreeBranchClass :=
  (M.data.incidence.atomKind (R), tree.rootBranchClass 0, tree.rootBranchClass 1)

end Section14DescendantTree

/-- Read root data from a representative selected inside the original
quotient. No representative-independence or injectivity is postulated. -/
def section14TreeClassRootSplit {n : ℕ} (treeClass : Section14DescendantTreeClass n) :
    AtomKind × Section14TreeBranchClass × Section14TreeBranchClass :=
  treeClass.out.2.rootSplit

/-- The actual selected representative gives the same exact order identity
for the class-level root data. -/
theorem section14TreeClassRootSplit_order {n : ℕ} (treeClass : Section14DescendantTreeClass n) :
    n = 1 + section14TreeBranchOrder (section14TreeClassRootSplit treeClass).2.1 +
      section14TreeBranchOrder (section14TreeClassRootSplit treeClass).2.2 :=
  treeClass.out.2.rootBranchClass_order_sum

end
end Boltzmann.Molecule
