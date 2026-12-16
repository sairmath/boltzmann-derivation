module

public import Boltzmann.Molecule.Cutting.ToyCutOperation

/-! # Original carriers in residual-only consecutive cuts

The second output is decoded through the first fixed remainder, rather than
identified with an unrelated carrier of the same size. Its atoms are exactly
the original atoms outside the first cut and on the indicated second side.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Standalone restriction preserves each original atom's layer. -/
theorem toyCutOutput_atomLayer (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (a : (data.toyCutOutput hdata A side).incidence.Atom) :
    (data.toyCutOutput hdata A side).layers.atomLayer a =
      data.layers.atomLayer (data.toyCutOutputAtoms hdata A side a).1 := rfl

/-- Exact original atom carrier of the second free output or fixed remainder. -/
def toyCutSecondOutputAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutSecondOutput hdata A B side).incidence.Atom ≃
      {a : data.incidence.Atom // decide (a ∈ A) = false ∧ decide (a ∈ B) = side} := by
  let first := data.toyCutOutputAtoms hdata A false
  let second := (data.toyCutOutput hdata A false).toyCutOutputAtoms
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side
  have selected (a : (data.toyCutOutput hdata A false).incidence.Atom) :
      decide (a ∈ data.toyCutRemainingSelection hdata A B) =
        decide ((first a).1 ∈ B) := by
    simp only [mem_toyCutRemainingSelection, first]
  refine
    { toFun := fun a => ⟨(first (second a).1).1,
        (first (second a).1).2, (selected (second a).1).symm.trans (second a).2⟩
      invFun := fun a => second.symm
        ⟨first.symm ⟨a.1, a.2.1⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [selected, Equiv.apply_symm_apply]
    exact a.2.2
  · intro a
    apply second.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact first.symm_apply_apply (second a).1
  · intro a
    apply Subtype.ext
    dsimp only
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The new second free carrier is precisely `B \ A`, not all of a
cardinality-matched original or intermediate atom type. -/
def toyCutSecondFreeAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.toyCutSecondOutput hdata A B true).incidence.Atom ≃ ↥(B \ A) :=
  (data.toyCutSecondOutputAtoms hdata A B true).trans
    (Equiv.subtypeEquivRight fun a => by simp [Finset.mem_sdiff, and_comm])

/-- For a legal disjoint second cut, its free output contains exactly the
requested original atoms, with the explicit composed identity map. -/
def toyCutSecondFreeAtoms_of_disjoint (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.Atom ≃ ↥B :=
  (data.toyCutSecondFreeAtoms hdata A B).trans
    (Equiv.subtypeEquivRight fun a => by
      rw [Finset.mem_sdiff]
      exact ⟨And.left, fun h => ⟨h, fun ha => Finset.disjoint_left.mp hdis ha h⟩⟩)

/-- The final fixed remainder contains exactly the original atoms outside
both cuts. -/
def toyCutSecondFixedAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.toyCutSecondOutput hdata A B false).incidence.Atom ≃ ↥((A ∪ B)ᶜ) :=
  (data.toyCutSecondOutputAtoms hdata A B false).trans
    (Equiv.subtypeEquivRight fun a => by simp)

/-- The composed original-atom decoder commutes with actual layer data. -/
theorem toyCutSecondOutput_atomLayer (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool)
    (a : (data.toyCutSecondOutput hdata A B side).incidence.Atom) :
    (data.toyCutSecondOutput hdata A B side).layers.atomLayer a =
      data.layers.atomLayer (data.toyCutSecondOutputAtoms hdata A B side a).1 := rfl

/-- Actual second free atom count, derived from its proved original-identity
equivalence. The equivalence is not inferred from this count. -/
theorem toyCutSecondFree_atomCount (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    (data.toyCutSecondOutput hdata A B true).incidence.atomCount = (B \ A).card := by
  have h := Fintype.card_congr (data.toyCutSecondFreeAtoms hdata A B)
  simpa only [Identity.card, Fintype.card_coe] using h

end
end Boltzmann.Molecule.MoleculeData
