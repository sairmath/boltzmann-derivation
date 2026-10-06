module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryCore

/-!
# Continue an actual cut tree on its exact final saved reader

The continuation is indexed by the SAME actual final molecule and reader.
Only the last fixed leaf is refined. Every previously emitted free leaf
keeps its identity and position. This is a generic actual-cut operation,
not a replacement by isomorphic data or an assumed output history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section15NativeCutTree
noncomputable section

def lastLeaf {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output) : ToyCutReadOutput source d :=
  match tree with
  | .leaf output => output
  | .cut _ _ _ fixed => fixed.lastLeaf

theorem leaves_ne_nil {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output) : tree.leaves ≠ [] := by
  induction tree with
  | leaf output => exact List.cons_ne_nil _ _
  | cut formed A free fixed _ fixedIH =>
    intro equal
    exact fixedIH (List.append_eq_nil_iff.mp equal).2

theorem lastLeaf_eq_getLast {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output) :
    tree.lastLeaf = tree.leaves.getLast tree.leaves_ne_nil := by
  induction tree with
  | leaf output => rfl
  | cut formed A free fixed _ fixedIH =>
    change fixed.lastLeaf = (free.leaves ++ fixed.leaves).getLast _
    rw [List.getLast_append_of_ne_nil _ fixed.leaves_ne_nil]
    exact fixedIH

theorem lastLeaf_eq_of_leaves {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output) (earlier : List (ToyCutReadOutput source d))
    (final : ToyCutReadOutput source d) (equal : tree.leaves = earlier ++ [final]) :
    tree.lastLeaf = final := by
  simp only [tree.lastLeaf_eq_getLast, equal, List.getLast_concat]

/-- Refine exactly the final saved fixed leaf, with its literal reader. -/
def graftLast {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output)
    (continuation : Section15NativeCutTree source d tree.lastLeaf) :
    Section15NativeCutTree source d output :=
  match tree with
  | .leaf _ => continuation
  | .cut formed A free fixed => .cut formed A free (fixed.graftLast continuation)

theorem graftLast_leaves {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output)
    (continuation : Section15NativeCutTree source d tree.lastLeaf) :
    (tree.graftLast continuation).leaves = tree.leaves.dropLast ++ continuation.leaves := by
  induction tree with
  | leaf output => rfl
  | cut formed A free fixed _ fixedIH =>
    rw [graftLast, leaves, leaves, fixedIH, List.dropLast_append_of_ne_nil fixed.leaves_ne_nil,
      List.append_assoc]
    rfl

/-- Exact prefix replacement, with the equality of FINAL READERS required
by the dependent continuation type, not merely equality of molecules. -/
theorem graftLast_leaves_of_eq {source : RawIncidence} {d : ℕ} {output : ToyCutReadOutput source d}
    (tree : Section15NativeCutTree source d output)
    (earlier : List (ToyCutReadOutput source d)) (final : ToyCutReadOutput source d)
    (equal : tree.leaves = earlier ++ [final])
    (continuation : Section15NativeCutTree source d tree.lastLeaf) :
    (tree.graftLast continuation).leaves = earlier ++ continuation.leaves := by
  rw [graftLast_leaves, equal, List.dropLast_concat]

end
end Boltzmann.Molecule.Section15NativeCutTree
