module

public import Boltzmann.Molecule.Cutting.Section15NativeClassification
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Good and bad counts on qualified native component identities

Source: Definition 9.4, Remark 9.5 and equation (15.1). The counted carrier
is a dependent pair of the literal output position and an ACTUAL native
MoleculeComponent of that output. The inventory TYPE requires every leaf
to be one qualified native component or to have no native components.
Consequently a classifier on the whole leaf is a classifier on its unique
component. This interface cannot silently classify a disconnected leaf;
general multicomponent leaves require actual component restrictions first.
Good and bad use independent subtype predicates and may overlap. A use in
an actual cut sequence additionally supplies its free-before-fixed tree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- Only one-component or component-empty actual leaves can enter this
inventory. Qualification must be proved from the input and execution, not
postulated as a final shape/count claim. Atom-free is not sufficient. -/
structure Section15QualifiedNativeInventory (source : MoleculeData) (d : ℕ) where
  outputs : List (Section15NativeOutput source d)
  qualified : ∀ output ∈ outputs,
    Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent

/-- Positions distinguish repeated outputs; the second coordinate is the
unique actual native component, and empty leaves contribute no entries. -/
abbrev Section15QualifiedNativeComponentPosition {source : MoleculeData} {d : ℕ}
    (inventory : Section15QualifiedNativeInventory source d) :=
  Σ i : Fin inventory.outputs.length,
    (inventory.outputs.get i).1.1.incidence.MoleculeComponent

theorem Section15QualifiedNativeInventory.component_native
    {source : MoleculeData} {d : ℕ} (inventory : Section15QualifiedNativeInventory source d)
    (entry : Section15QualifiedNativeComponentPosition inventory) :
    Section15NativeCComponent (inventory.outputs.get entry.1).1.1 := by
  rcases inventory.qualified _ (List.get_mem inventory.outputs entry.1) with native | empty
  · exact native
  · exact (empty.false entry.2).elim

/-- No two different native components are collapsed by a whole-leaf
classifier: uniqueness is part of the enforced inventory qualification. -/
theorem Section15QualifiedNativeInventory.component_unique
    {source : MoleculeData} {d : ℕ} (inventory : Section15QualifiedNativeInventory source d)
    (i : Fin inventory.outputs.length)
    (a b : (inventory.outputs.get i).1.1.incidence.MoleculeComponent) : a = b := by
  have native := inventory.component_native ⟨i, a⟩
  letI := (Nat.card_eq_one_iff_unique.mp native.2.2.2).1
  exact Subsingleton.elim a b

def section15QualifiedNativeGoodCount {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (inventory : Section15QualifiedNativeInventory source d) : ℕ :=
  Nat.card {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
      (inventory.outputs.get entry.1)}

def section15QualifiedNativeBadCount {source : MoleculeData} {d : ℕ}
    (inventory : Section15QualifiedNativeInventory source d) : ℕ :=
  Nat.card {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Bad (inventory.outputs.get entry.1)}

/-- The actual first component supplies an actual counted good identity. -/
theorem section15QualifiedNativeGoodCount_pos {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (inventory : Section15QualifiedNativeInventory source d)
    (i : Fin inventory.outputs.length)
    (good : Section15NativeOutput.Good epsilon support
      (inventory.outputs.take i.val) (inventory.outputs.get i)) :
    1 ≤ section15QualifiedNativeGoodCount epsilon support inventory := by
  have positive : 0 < Nat.card (inventory.outputs.get i).1.1.incidence.MoleculeComponent := by
    rw [good.1.2.2.2]; omega
  obtain ⟨component⟩ := (Nat.card_pos_iff.mp positive).1
  let entry : Section15QualifiedNativeComponentPosition inventory := ⟨i, component⟩
  have counted : Section15NativeOutput.Good epsilon support
      (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) := good
  letI : Nonempty {entry : Section15QualifiedNativeComponentPosition inventory //
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
        (inventory.outputs.get entry.1)} := ⟨⟨entry, counted⟩⟩
  exact Nat.card_pos

/-- Pointwise exclusion on the complete actual outputs proves the native
bad-component subtype empty; no deletion of atom-free pieces is used. -/
theorem section15QualifiedNativeBadCount_zero {source : MoleculeData} {d : ℕ}
    (inventory : Section15QualifiedNativeInventory source d)
    (noBad : ∀ output ∈ inventory.outputs, ¬ Section15NativeOutput.Bad output) :
    section15QualifiedNativeBadCount inventory = 0 := by
  letI : IsEmpty {entry : Section15QualifiedNativeComponentPosition inventory //
      Section15NativeOutput.Bad (inventory.outputs.get entry.1)} :=
    ⟨fun entry => noBad _ (List.get_mem inventory.outputs entry.1.1) entry.2⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Original equation (15.1), with its exact coefficient and independent
native counts, follows from one genuine good component and no bad ones. -/
theorem section15QualifiedNative_weighted_gain_of_one_good_no_bad {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (inventory : Section15QualifiedNativeInventory source d)
    (good : 1 ≤ section15QualifiedNativeGoodCount epsilon support inventory)
    (bad : section15QualifiedNativeBadCount inventory = 0) :
    initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
        (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ≥ initialLinkUpsilon d / 2 := by
  have nonnegative : 0 ≤ initialLinkUpsilon d / 2 := le_of_lt (div_pos (initialLinkUpsilon_pos d) (by norm_num))
  have goodReal : (1 : ℝ) ≤ (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by exact_mod_cast good
  rw [bad, Nat.cast_zero, mul_zero, sub_zero]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left goodReal nonnegative

end
end Boltzmann.Molecule
