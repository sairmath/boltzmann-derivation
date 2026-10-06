module

public import Boltzmann.Molecule.Cutting.Section15GrowthNativeInventory
public import Mathlib.Data.Fintype.Fin

/-!
# Genuine component-position counts for growth shapes

Source: Definition9.4's native component carrier and Proposition15.1 case(1).
The position includes the literal output index and its actual native
component. Counting a {33A} shape here does NOT assert that it is Good.
The conversion to leaf positions is proved using one-component qualification,
not by replacing actual components with a list length.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

def section15GrowthNativeShapeCount {source : MoleculeData} {d : ℕ}
    (inventory : Section15QualifiedNativeInventory source d) (shape : RawIncidence → Prop) : ℕ :=
  Nat.card {entry : Section15QualifiedNativeComponentPosition inventory //
    shape (inventory.outputs.get entry.1).1.1.incidence}

theorem Section15QualifiedNativeInventory.native_of_positive_atoms
    {source : MoleculeData} {d : ℕ} (inventory : Section15QualifiedNativeInventory source d)
    (output : Section15NativeOutput source d) (member : output ∈ inventory.outputs)
    (formed : output.1.1.WellFormed) (positive : 0 < output.1.1.incidence.atomCount) :
    Section15NativeCComponent output.1.1 := by
  rcases inventory.qualified output member with qualified | empty
  · exact qualified
  · have card : 0 < Fintype.card output.1.1.incidence.Atom := by
      simpa only [Identity.card] using positive
    obtain ⟨atom⟩ := Fintype.card_pos_iff.mp card
    exact (empty.false
      (output.1.1.incidence.moleculeComponentOfAtom formed.atomsHaveTwoBottomPorts atom)).elim

private theorem positions_filter_card {α : Type*} (outputs : List α) (P : α → Prop) :
    (Finset.univ.filter fun i : Fin outputs.length => P (outputs.get i)).card =
      (outputs.filter fun output => decide (P output)).length := by
  induction outputs with
  | nil => simp
  | cons output rest ih =>
      erw [Fin.card_filter_univ_succ (fun i : Fin (rest.length + 1) => P ((output :: rest).get i))]
      simp only [List.get_cons_zero, List.get_cons_succ', ih]
      by_cases holds : P output <;> simp [holds]

/-- Each qualified one-component shape position contributes exactly one
actual component, with multiplicities and repeated output positions kept. -/
theorem section15GrowthNativeShapeCount_eq_filter
    {source : MoleculeData} {d : ℕ} (inventory : Section15QualifiedNativeInventory source d)
    (shape : RawIncidence → Prop)
    (qualified : ∀ output ∈ inventory.outputs, shape output.1.1.incidence →
      Section15NativeCComponent output.1.1) :
    section15GrowthNativeShapeCount inventory shape =
      ((inventory.outputs.map (fun output => output.1.1)).filter
        (fun data => decide (shape data.incidence))).length := by
  let Entry := {entry : Section15QualifiedNativeComponentPosition inventory //
    shape (inventory.outputs.get entry.1).1.1.incidence}
  let indices := Finset.univ.filter fun i : Fin inventory.outputs.length =>
    shape (inventory.outputs.get i).1.1.incidence
  let forget (entry : Entry) : {i // i ∈ indices} :=
    ⟨entry.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, entry.property⟩⟩
  have injective : Function.Injective forget := by
    rintro ⟨⟨i, c⟩, hc⟩ ⟨⟨j, e⟩, he⟩ same
    have index : i = j := congrArg Subtype.val same
    subst j
    have component : c = e := inventory.component_unique i c e
    subst e
    rfl
  have surjective : Function.Surjective forget := by
    intro i
    have shapeAt := (Finset.mem_filter.mp i.property).2
    have native := qualified _ (List.get_mem inventory.outputs i.val) shapeAt
    obtain ⟨component⟩ := (Nat.card_eq_one_iff_unique.mp native.2.2.2).2
    exact ⟨⟨⟨i.val, component⟩, shapeAt⟩, rfl⟩
  have count := Nat.card_congr (Equiv.ofBijective forget ⟨injective, surjective⟩)
  have filter := positions_filter_card inventory.outputs
    (fun output => shape output.1.1.incidence)
  change Nat.card Entry = _
  rw [count]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [filter, List.filter_map, List.length_map]
  rfl

/-- With proved no-empty edges, complete Bad is exactly Four on every
actual component position, regardless of whether that position is also Good. -/
theorem section15GrowthNativeBadCount_eq_four
    {source : MoleculeData} {d : ℕ} (inventory : Section15QualifiedNativeInventory source d)
    (noEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) :
    section15QualifiedNativeBadCount inventory =
      section15GrowthNativeShapeCount inventory
        (fun M => M.PieceIsFour Finset.univ Finset.univ) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro entry
  constructor
  · intro bad
    rcases bad.2 with four | empty
    · exact four
    · obtain ⟨edge, _, form⟩ := empty
      have member := ((inventory.outputs.get entry.1).1.1.incidence.mem_emptyEndEdges edge).mpr form
      rw [noEmpty _ (List.get_mem inventory.outputs entry.1)] at member
      exact (Finset.notMem_empty edge member).elim
  · intro four
    exact ⟨inventory.component_native entry, Or.inl four⟩

end
end Boltzmann.Molecule
