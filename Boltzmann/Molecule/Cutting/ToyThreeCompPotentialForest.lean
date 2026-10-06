module

public import Boltzmann.Molecule.Cutting.ToyThreeCompPotentialCount
public import Boltzmann.Molecule.Cutting.ToyForestCount

/-!
# Model II: cancellation of untouched forest components

The boundary map is used only on affected components. Whole untouched
components cancel in the component difference, including when the current
molecule is a forest with several components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Restriction of the actual boundary injection to a selected family,
without supposing that the original forest was connected. -/
theorem toy_forest_selected_boundary_card (M : RawIncidence)
    {S B : Finset M.Atom} (hBS : B ⊆ S)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hBconn : (M.bondSimpleGraph B).Preconnected)
    (C : Finset (M.BondComponent (S \ B))) :
    (M.toySelectedComponentAtoms (S \ B) C ∩ M.toyBoundaryAtoms S B).card =
      (C ∩ Finset.univ.image (M.toyBoundaryComponent S B)).card := by
  apply Finset.card_bij (fun q hq => M.toyBoundaryComponent S B
    ⟨q, (Finset.mem_inter.mp hq).2⟩)
  · intro q hq
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨⟨q, (Finset.mem_inter.mp hq).2⟩,
      Finset.mem_univ _, rfl⟩⟩
    exact (M.mem_toySelectedComponentAtoms (S \ B) C
      ⟨q, (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).1⟩).mp (Finset.mem_inter.mp hq).1
  · intro q hq r hr heq
    exact congrArg Subtype.val (M.toyBoundaryComponent_injective hBS hforest hBconn heq)
  · intro c hc
    obtain ⟨q, _, hqc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
    have hqc' : M.atomBondComponent (S \ B) ⟨q.1, (Finset.mem_filter.mp q.2).1⟩ = c := hqc
    have hqC : q.1 ∈ M.toySelectedComponentAtoms (S \ B) C :=
      (M.mem_toySelectedComponentAtoms (S \ B) C
        ⟨q.1, (Finset.mem_filter.mp q.2).1⟩).mpr (hqc'.symm ▸ (Finset.mem_inter.mp hc).1)
    exact ⟨q.1, Finset.mem_inter.mpr ⟨hqC, q.2⟩, hqc⟩

/-- The forest component difference after whole-component cleanup. The
displayed inclusion says that cleanup retained every untouched component;
all resulting counts are then derived from the existing boundary injection. -/
theorem toy_forest_component_difference_retained (M : RawIncidence)
    {S B : Finset M.Atom} (hBS : B ⊆ S) (hB : B.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hBconn : (M.bondSimpleGraph B).Preconnected)
    (C : Finset (M.BondComponent (S \ B)))
    (hkeep : Finset.univ \ Finset.univ.image (M.toyBoundaryComponent S B) ⊆ C) :
    (M.bondComponentNumber S : ℤ) - M.bondComponentNumber (M.toySelectedComponentAtoms (S \ B) C) =
      1 - (M.toySelectedComponentAtoms (S \ B) C ∩ M.toyBoundaryAtoms S B).card := by
  let affected := Finset.univ.image (M.toyBoundaryComponent S B)
  have hAC : affected.card = (M.toyBoundaryAtoms S B).card := by
    rw [Finset.card_image_of_injective _ (M.toyBoundaryComponent_injective hBS hforest hBconn)]
    exact Fintype.card_coe _
  have heq : C \ affected = Finset.univ \ affected := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro h
      exact ⟨hkeep (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, h⟩), h⟩
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ affected)
  have hpart := Finset.card_sdiff_add_card_inter C affected
  rw [heq] at hpart
  have hcut := M.toy_forest_component_difference hBS hB hforest hBconn
  rw [M.toy_componentNumber_selected_eq,
    M.toy_forest_selected_boundary_card hBS hforest hBconn]
  change (M.bondComponentNumber S : ℤ) - C.card = 1 - (C ∩ affected).card
  change ((Finset.univ : Finset (M.BondComponent (S \ B))).card : ℤ) -
    M.bondComponentNumber S = (M.toyBoundaryAtoms S B).card - 1 at hcut
  omega

end Boltzmann.Molecule.RawIncidence
