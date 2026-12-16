module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNativeCounts

/-!
# Joint common-source pullback of actual weak-good outputs

Source: the weak alternatives in (9.46). Precomposition uses one reader
for the entire current/prior list. This preserves cross-output time
conditions, unlike giving each output an independent image support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M N : RawIncidence} {d : ℕ}

/-- Decorate the very same complete output by composition with one
earlier actual reader; no molecule, cut, or list order is changed. -/
def section15ReadPullback
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d N)
    (output : ToyCutReadOutput N d) : ToyCutReadOutput M d :=
  ⟨output.1, output.2 ∘ reader⟩

theorem Section15NativeWeakGoodThree.pullback
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d N)
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior : List (ToyCutReadOutput N d)} {output : ToyCutReadOutput N d}
    (good : N.Section15NativeWeakGoodThree d epsilon (reader '' support) prior output) :
    M.Section15NativeWeakGoodThree d epsilon support
      (prior.map (section15ReadPullback reader)) (section15ReadPullback reader output) := by
  obtain ⟨shape, a, singleton, kind, fixed, velocity | time⟩ := good
  · obtain ⟨p, q, atP, atQ, different, endP, endQ, close⟩ := velocity
    exact ⟨shape, a, singleton, kind, fixed, Or.inl
      ⟨p, q, atP, atQ, different, endP, endQ,
        fun z hz => close (reader z) ⟨z, hz, rfl⟩⟩⟩
  · obtain ⟨earlier, member, b, p, atB, nonfixed, close⟩ := time
    exact ⟨shape, a, singleton, kind, fixed, Or.inr
      ⟨section15ReadPullback reader earlier, List.mem_map.mpr ⟨earlier, member, rfl⟩,
        b, p, atB, nonfixed, fun z hz => close (reader z) ⟨z, hz, rfl⟩⟩⟩

theorem section15_native_good_pullback_card
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d N)
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (outputs : List (ToyCutReadOutput N d)) :
    (N.section15NativeWeakGoodIndices d epsilon (reader '' support) outputs).card ≤
      (M.section15NativeWeakGoodIndices d epsilon support
        (outputs.map (section15ReadPullback reader))).card := by
  let original := N.section15NativeWeakGoodIndices d epsilon (reader '' support) outputs
  let target := M.section15NativeWeakGoodIndices d epsilon support
    (outputs.map (section15ReadPullback reader))
  let assign (i : Fin outputs.length) : Fin (outputs.map (section15ReadPullback reader)).length :=
    ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  have selected (i : Fin outputs.length) (member : i ∈ original) : assign i ∈ target := by
    have good := (Finset.mem_filter.mp member).2
    have transferred := good.pullback reader
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [← List.map_take, List.get_eq_getElem, List.getElem_map] using transferred
  have injective : Function.Injective assign := by
    intro i j same
    have sameVal : (assign i).val = (assign j).val := congrArg Fin.val same
    exact Fin.ext sameVal
  calc
    original.card = (original.image assign).card := (Finset.card_image_of_injective _ injective).symm
    _ ≤ target.card := Finset.card_le_card (by
      intro i member
      obtain ⟨j, inGood, rfl⟩ := Finset.mem_image.mp member
      exact selected j inGood)

/-- Appending genuinely later outputs cannot invalidate a witness in
the existing prefix, whose exact earlier list is unchanged. -/
theorem section15_native_good_card_le_append
    (epsilon : ℝ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (outputs later : List (ToyCutReadOutput M d)) :
    (M.section15NativeWeakGoodIndices d epsilon support outputs).card ≤
      (M.section15NativeWeakGoodIndices d epsilon support (outputs ++ later)).card := by
  let original := M.section15NativeWeakGoodIndices d epsilon support outputs
  let target := M.section15NativeWeakGoodIndices d epsilon support (outputs ++ later)
  let assign (i : Fin outputs.length) : Fin (outputs ++ later).length :=
    ⟨i.val, by simp only [List.length_append]; omega⟩
  have selected (i : Fin outputs.length) (member : i ∈ original) : assign i ∈ target := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have good := (Finset.mem_filter.mp member).2
    simpa only [assign, List.get_eq_getElem, List.getElem_append_left i.isLt,
      List.take_append_of_le_length (Nat.le_of_lt i.isLt)] using good
  have injective : Function.Injective assign := by
    intro i j same
    have sameVal : (assign i).val = (assign j).val := congrArg Fin.val same
    exact Fin.ext sameVal
  calc
    original.card = (original.image assign).card := (Finset.card_image_of_injective _ injective).symm
    _ ≤ target.card := Finset.card_le_card (by
      intro i member
      obtain ⟨j, inGood, rfl⟩ := Finset.mem_image.mp member
      exact selected j inGood)

end
end Boltzmann.Molecule.RawIncidence
