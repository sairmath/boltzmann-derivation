module

public import Boltzmann.Estimates.Prop1217ActualReachedPairGeometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# At most two injective endpoint charges use one unordered pair

Map each actual charge to an identity with an unordered endpoint pair.
Its injectively assigned first endpoint belongs to that pair. A fiber
therefore injects into the pair's two-element support, independently of
orientation or multiplicity elsewhere in the original family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical

/-- Endpoint injectivity derives the actual two-to-one pair fiber bound;
neither pair-reader injectivity nor a supplied fiber bound is required. -/
theorem q1217_endpoint_pair_charge_count {ι α β : Type*} [Fintype ι]
    (first : ι → α) (injective : Function.Injective first)
    (reader : β → Sym2 α) (assigned : ι → β) (target : Finset β)
    (covered : ∀ i, assigned i ∈ target)
    (incident : ∀ i, first i ∈ reader (assigned i)) :
    Fintype.card ι ≤ 2 * target.card := by
  have fibers (edge : β) : (Finset.univ.filter fun i => assigned i = edge).card ≤ 2 := by
    have subset : (Finset.univ.filter fun i => assigned i = edge).image first ⊆ (reader edge).toFinset := by
      intro ending selected
      obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp selected
      apply Sym2.mem_toFinset.mpr
      simpa only [(Finset.mem_filter.mp member).2] using incident i
    have size : (reader edge).toFinset.card ≤ 2 := by
      rw [Sym2.card_toFinset]
      split_ifs <;> decide
    have bound := (Finset.card_le_card subset).trans size
    rwa [Finset.card_image_of_injective _ injective] at bound
  have count := Finset.card_le_mul_card_image_of_maps_to
    (s := (Finset.univ : Finset ι)) (t := target) (f := assigned)
    (fun i _ => covered i) 2 (fun edge _ => fibers edge)
  simpa only [Finset.card_univ] using count

end Boltzmann.HardSphere
