module

public import Boltzmann.Molecule.FiniteTouchRank

/-!
# Exact ranks and enumerations under participating-event order isomorphisms

This is finite-order algebra for the actual particle-line event sets in
Definition 3.1(1c), (2), (5a)--(5b) of the locked arXiv:2408.07818v3,
printed pages 25--26. An order isomorphism preserves the literal number
of strictly earlier participating events and the actual sorted enumeration.
The cardinal equality in the second statement is only the proof used by
`Fin.cast`; an order isomorphism already implies it. No trajectory, pair
orientation, port incidence, reduction, or semantic closure is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The literal earlier-event count is unchanged under an exact order
isomorphism of the complete participating carriers. -/
theorem finiteTouchRank_orderIso (source : Finset α) (target : Finset β)
    (iso : source ≃o target) (event : source) :
    (target.filter (fun earlier => earlier < (iso event).1)).card =
      (source.filter (fun earlier => earlier < event.1)).card := by
  classical
  symm
  apply Finset.card_bij
    (fun earlier member => (iso ⟨earlier, (Finset.mem_filter.mp member).1⟩).1)
  · intro earlier member
    exact Finset.mem_filter.mpr ⟨(iso _).2,
      iso.strictMono (Finset.mem_filter.mp member).2⟩
  · intro first firstMember second secondMember equal
    exact congrArg Subtype.val (iso.injective (Subtype.ext equal))
  · intro later member
    let earlier := iso.symm ⟨later, (Finset.mem_filter.mp member).1⟩
    have mapped : iso earlier = ⟨later, (Finset.mem_filter.mp member).1⟩ :=
      iso.apply_symm_apply _
    have before : earlier < event := by
      apply iso.lt_iff_lt.mp
      rw [mapped]
      exact (Finset.mem_filter.mp member).2
    exact ⟨earlier.1, Finset.mem_filter.mpr ⟨earlier.2, before⟩,
      congrArg Subtype.val mapped⟩

/-- Exact sorted-event naturality, retaining the same ordinal rank. The
explicit cardinal equality only fixes the dependent index cast. -/
theorem orderEmbOfFin_orderIso (source : Finset α) (target : Finset β)
    (iso : source ≃o target) (cardinalEq : source.card = target.card)
    (index : Fin source.card) :
    (iso (source.orderIsoOfFin rfl index)).1 =
      target.orderEmbOfFin rfl (Fin.cast cardinalEq index) := by
  have sorted : (fun position : Fin source.card =>
      (iso (source.orderIsoOfFin rfl position)).1) =
        target.orderEmbOfFin cardinalEq.symm := by
    apply Finset.orderEmbOfFin_unique
    · intro position
      exact (iso _).2
    · exact (OrderEmbedding.subtype _).strictMono.comp
        (iso.strictMono.comp (source.orderIsoOfFin rfl).strictMono)
  have atIndex := congrFun sorted index
  exact atIndex.trans ((Finset.orderEmbOfFin_eq_orderEmbOfFin_iff
    (h := cardinalEq.symm) (h' := rfl)).mpr rfl)

end Boltzmann.Molecule
