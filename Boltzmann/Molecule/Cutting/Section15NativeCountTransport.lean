module

public import Boltzmann.Molecule.Cutting.Section15NativeCounts
public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNativeCounts

/-!
# Sufficient weak-good positions inject into actual component counts

Source: Definition 9.4 and Proposition 15.10. Each counted output position
retains its own reader and original prefix. The type-enforced inventory
has one component or none at each leaf; the genuine fixed port of a weak
three supplies its actual native component. No arbitrary same-data output
is selected, and no weak criterion is renamed as full GoodThree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

theorem section15QualifiedNativeGoodCount_ge_weak {source : MoleculeData} {d : ℕ}
    (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (inventory : Section15QualifiedNativeInventory source d) :
    (source.incidence.section15NativeWeakGoodIndices d epsilon support
      (inventory.outputs.map Sigma.fst)).card ≤
      section15QualifiedNativeGoodCount epsilon support inventory := by
  let weakIndices := source.incidence.section15NativeWeakGoodIndices d epsilon support
    (inventory.outputs.map Sigma.fst)
  let GoodEntry := {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
      (inventory.outputs.get entry.1)}
  have target (i : {i // i ∈ weakIndices}) :
      ∃ entry : GoodEntry, entry.val.1.val = i.val.val := by
    let j : Fin inventory.outputs.length := ⟨i.val.val, by simpa only [List.length_map] using i.val.isLt⟩
    have weak : source.incidence.Section15NativeWeakGoodThree d epsilon support
        ((inventory.outputs.take j.val).map Sigma.fst) (inventory.outputs.get j).1 := by
      have original := (Finset.mem_filter.mp i.property).2
      simpa only [← List.map_take, List.get_eq_getElem, List.getElem_map] using original
    have witnesses := weak
    obtain ⟨_, a, _, _, ⟨p, _, _⟩, _⟩ := witnesses
    let component := (inventory.outputs.get j).1.1.incidence.moleculeComponentOfEdge
      ((inventory.outputs.get j).1.1.incidence.portEdge p)
    let entry : Section15QualifiedNativeComponentPosition inventory := ⟨j, component⟩
    have native := inventory.component_native entry
    refine ⟨⟨entry, ?_⟩, rfl⟩
    exact Section15NativeOutput.good_of_weak epsilon support
      (inventory.outputs.take j.val) (inventory.outputs.get j) native weak
  let assign (i : {i // i ∈ weakIndices}) : GoodEntry := Classical.choose (target i)
  have injective : Function.Injective assign := by
    intro i j equal
    apply Subtype.ext
    apply Fin.ext
    exact (Classical.choose_spec (target i)).symm.trans
      ((congrArg (fun entry : GoodEntry => entry.val.1.val) equal).trans
        (Classical.choose_spec (target j)))
  calc
    _ = Nat.card {i // i ∈ weakIndices} := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl
    _ ≤ Nat.card GoodEntry := Nat.card_le_card_of_injective assign injective
    _ = _ := rfl

/-- With actual empty-end exclusion, every native bad component is a
Four at its same literal leaf position. Unique native components make
the position map injective; no disconnected output is collapsed. -/
theorem section15QualifiedNativeBadCount_le_four {source : MoleculeData} {d : ℕ}
    (inventory : Section15QualifiedNativeInventory source d)
    (noEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) :
    section15QualifiedNativeBadCount inventory ≤
      (Finset.univ.filter fun i : Fin inventory.outputs.length =>
        (inventory.outputs.get i).1.1.incidence.PieceIsFour Finset.univ Finset.univ).card := by
  let BadEntry := {entry : Section15QualifiedNativeComponentPosition inventory //
    Section15NativeOutput.Bad (inventory.outputs.get entry.1)}
  let fourIndices := Finset.univ.filter fun i : Fin inventory.outputs.length =>
    (inventory.outputs.get i).1.1.incidence.PieceIsFour Finset.univ Finset.univ
  have four (entry : BadEntry) : entry.val.1 ∈ fourIndices := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases entry.property.2 with shape | empty
    · exact shape
    · obtain ⟨edge, _, form⟩ := empty
      have member := ((inventory.outputs.get entry.val.1).1.1.incidence.mem_emptyEndEdges edge).mpr form
      rw [noEmpty _ (List.get_mem inventory.outputs entry.val.1)] at member
      exact (Finset.notMem_empty edge member).elim
  let assign (entry : BadEntry) : {i // i ∈ fourIndices} := ⟨entry.val.1, four entry⟩
  have injective : Function.Injective assign := by
    rintro ⟨⟨i, c⟩, badI⟩ ⟨⟨j, e⟩, badJ⟩ same
    have index : i = j := congrArg Subtype.val same
    subst j
    have component : c = e := inventory.component_unique i c e
    subst e
    rfl
  calc
    _ = Nat.card BadEntry := rfl
    _ ≤ Nat.card {i // i ∈ fourIndices} := Nat.card_le_card_of_injective assign injective
    _ = _ := by simp only [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl

end
end Boltzmann.Molecule
