module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodNativeCounts
public import Mathlib.Data.List.NodupEquivFin

/-!
# Same-reader weak-good counts under ordered insertion and support restriction

Source: Definition 8.16 and the sufficient time alternative in (9.46).
An order embedding of actual reader positions carries each genuinely
earlier witness into the new strict earlier prefix. Equal molecule data
alone are never used to replace a reader or identify positions. This
applies when actual component-empty residual leaves are inserted at their
correct positions in a cut tree; their emptiness is not needed for this
lower-bound monotonicity itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence} {d : ℕ}

theorem Section15NativeWeakGoodThree.mono
    {epsilon : ℝ} {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior extended : List (ToyCutReadOutput M d)} {output : ToyCutReadOutput M d}
    (good : M.Section15NativeWeakGoodThree d epsilon support prior output)
    (restriction : smaller ⊆ support) (earlier : ∀ previous ∈ prior, previous ∈ extended) :
    M.Section15NativeWeakGoodThree d epsilon smaller extended output := by
  obtain ⟨shape, a, singleton, kind, fixed, velocity | time⟩ := good
  · obtain ⟨p, q, atP, atQ, different, endP, endQ, close⟩ := velocity
    exact ⟨shape, a, singleton, kind, fixed, Or.inl
      ⟨p, q, atP, atQ, different, endP, endQ, fun z hz => close z (restriction hz)⟩⟩
  · obtain ⟨previous, member, b, p, atB, form, close⟩ := time
    exact ⟨shape, a, singleton, kind, fixed, Or.inr
      ⟨previous, earlier previous member, b, p, atB, form, fun z hz => close z (restriction hz)⟩⟩

theorem section15_native_weak_good_card_mono
    (epsilon : ℝ) {support smaller : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    (restriction : smaller ⊆ support) {outputs extended : List (ToyCutReadOutput M d)}
    (ordered : outputs.Sublist extended) :
    (M.section15NativeWeakGoodIndices d epsilon support outputs).card ≤
      (M.section15NativeWeakGoodIndices d epsilon smaller extended).card := by
  obtain ⟨embedding, same⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp ordered
  let original := M.section15NativeWeakGoodIndices d epsilon support outputs
  let target := M.section15NativeWeakGoodIndices d epsilon smaller extended
  have selected (i : Fin outputs.length) (member : i ∈ original) : embedding i ∈ target := by
    have good := (Finset.mem_filter.mp member).2
    have prior : ∀ previous ∈ outputs.take i.val, previous ∈ extended.take (embedding i).val := by
      intro previous member
      obtain ⟨k, bound, equal⟩ := List.mem_take_iff_getElem.mp member
      have inside : k < outputs.length := by omega
      let j : Fin outputs.length := ⟨k, inside⟩
      have before : j < i := by change k < i.val; omega
      have orderedBefore := embedding.strictMono before
      apply List.mem_take_iff_getElem.mpr
      refine ⟨(embedding j).val, by have := (embedding j).isLt; change j.val < i.val at before; omega, ?_⟩
      exact (same j).symm.trans equal
    have transferred := good.mono restriction prior
    rw [same i] at transferred
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, transferred⟩
  calc
    original.card = (original.image embedding).card :=
      (Finset.card_image_of_injective _ embedding.injective).symm
    _ ≤ target.card := Finset.card_le_card (by
      intro i member
      obtain ⟨j, good, rfl⟩ := Finset.mem_image.mp member
      exact selected j good)

end
end Boltzmann.Molecule.RawIncidence
