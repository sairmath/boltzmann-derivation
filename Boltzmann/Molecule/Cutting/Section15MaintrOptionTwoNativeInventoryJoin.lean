module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryContinuation

/-!
# Exact saved-leaf continuation for Option 2 assembly

This wrapper uses the generic last-fixed-leaf graft. Its input equality
contains the entire dependent reader pair; data equality alone cannot
construct this continuation. The prefix is retained in its actual order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section

/-- Continue an exact saved leaf while retaining every preceding actual leaf. -/
def section15MaintrNativeContinue {source : RawIncidence} {d : ℕ}
    {root : ToyCutReadOutput source d} (tree : Section15NativeCutTree source d root)
    (earlier : List (ToyCutReadOutput source d)) (final : ToyCutReadOutput source d)
    (equal : tree.leaves = earlier ++ [final])
    (continuation : Section15NativeCutTree source d final) :
    Section15NativeCutTree source d root :=
  tree.graftLast ((tree.lastLeaf_eq_of_leaves earlier final equal).symm ▸ continuation)

private theorem leaves_cast {source : RawIncidence} {d : ℕ}
    {first last : ToyCutReadOutput source d} (equal : first = last)
    (tree : Section15NativeCutTree source d first) :
    (equal ▸ tree).leaves = tree.leaves := by
  subst last
  rfl

/-- Exact ordered append, with no permutation of prior-witness positions. -/
theorem section15MaintrNativeContinue_leaves {source : RawIncidence} {d : ℕ}
    {root : ToyCutReadOutput source d} (tree : Section15NativeCutTree source d root)
    (earlier : List (ToyCutReadOutput source d)) (final : ToyCutReadOutput source d)
    (equal : tree.leaves = earlier ++ [final])
    (continuation : Section15NativeCutTree source d final) :
    (section15MaintrNativeContinue tree earlier final equal continuation).leaves =
      earlier ++ continuation.leaves := by
  rw [section15MaintrNativeContinue, Section15NativeCutTree.graftLast_leaves,
    leaves_cast, equal, List.dropLast_concat]

end
end Boltzmann.Molecule
