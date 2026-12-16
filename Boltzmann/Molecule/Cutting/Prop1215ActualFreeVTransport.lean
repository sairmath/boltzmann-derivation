module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeRegionComponents
public import Boltzmann.Molecule.Cutting.UDMolecule

/-!
# Definition 12.14's original V survives on the actual free band

For lower and target regions contained in the actual free selection,
original lower-component paths lift through the literal atom equivalence.
Their original joining bond also lifts to an actual native joining bond.
Thus every retained original V atom belongs to native V. This is the
direction needed to transport the original bottom segment zone Y union V.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Original membership in Definition 12.14's V supplies actual native
V membership for the exact decoded lower and target regions. -/
theorem q1215_actual_free_definition1214V_forward
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A D W : Finset data.incidence.Atom) (lowerInside : D ⊆ A) (targetInside : W ⊆ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let lower := Finset.univ.filter (fun a => (atoms a).val ∈ D)
    let target := Finset.univ.filter (fun a => (atoms a).val ∈ W)
    ∀ a : free.incidence.Atom,
      (atoms a).val ∈ data.incidence.definition1214V hbond D W →
        a ∈ free.incidence.definition1214V native lower target := by
  intro free atoms native lower target a member
  let M := data.incidence
  obtain ⟨aD, bond, joined⟩ := (M.ud_mem_definition1214V hbond D W (atoms a).val).mp member
  have aLower : a ∈ lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, aD⟩
  let equiv := q1215_actual_free_region_atom_equiv data wf A D lowerInside
  have componentLift (b : free.incidence.Atom)
      (inComponent : (atoms b).val ∈ M.componentOfAtomIn D ⟨(atoms a).val, aD⟩) :
      b ∈ free.incidence.componentOfAtomIn lower ⟨a, aLower⟩ := by
    obtain ⟨bD, connected⟩ := (M.mem_componentOfAtomIn D ⟨(atoms a).val, aD⟩ (atoms b).val).mp inComponent
    let b₀ : free.incidence.AtomIn lower :=
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bD⟩⟩
    let a₀ : free.incidence.AtomIn lower := ⟨a, aLower⟩
    have same := q1215_actual_free_region_paths data wf A D lowerInside (equiv b₀) (equiv a₀) connected
    have nativeSame : free.incidence.SameBondComponentWithin lower b₀ a₀ := by
      change free.incidence.SameBondComponentWithin lower
        (equiv.symm (equiv b₀)) (equiv.symm (equiv a₀)) at same
      simpa only [equiv.symm_apply_apply] using same
    exact (free.incidence.mem_componentOfAtomIn lower a₀ b).mpr ⟨b₀.property, nativeSame⟩
  apply (free.incidence.ud_mem_definition1214V native lower target a).mpr
  refine ⟨aLower, ?_⟩
  rcases (M.ud_mem_udBondsBetween hbond _ W bond).mp joined with ⟨parent, child⟩ | ⟨parent, child⟩
  · have parentSelected := lowerInside (M.componentOfAtomIn_subset D ⟨(atoms a).val, aD⟩ parent)
    have childSelected := targetInside child
    obtain ⟨actual, _, _, first, last⟩ :=
      p1218_actual_free_selected_bond data wf hbond A bond parentSelected childSelected
    refine ⟨actual, (free.incidence.ud_mem_udBondsBetween native _ target actual).mpr (Or.inl ?_)⟩
    exact ⟨componentLift (native.parentAtom actual) (first.symm ▸ parent),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, last.symm ▸ child⟩⟩
  · have parentSelected := targetInside parent
    have childSelected := lowerInside (M.componentOfAtomIn_subset D ⟨(atoms a).val, aD⟩ child)
    obtain ⟨actual, _, _, first, last⟩ :=
      p1218_actual_free_selected_bond data wf hbond A bond parentSelected childSelected
    refine ⟨actual, (free.incidence.ud_mem_udBondsBetween native _ target actual).mpr (Or.inr ?_)⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, first.symm ▸ parent⟩,
      componentLift (native.childAtom actual) (last.symm ▸ child)⟩

end Boltzmann.Molecule.RawIncidence
