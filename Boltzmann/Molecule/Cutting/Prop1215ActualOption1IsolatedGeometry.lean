module

public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeIsolatedBudget
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# The original Option 1 isolated family pays for actual full components

Definition 12.14 selects entire lower-layer components having no bond to
the upper layer or Y. Once the current state lies in the three-part band,
every surviving atom in the upper layer or open middle lies in that same
upper-layer-or-Y target. Thus the actual free selection of the surviving
isolated region charges to the precise original family from Proposition 12.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The complement of Definition 12.14's V is a union of original lower
components, none of which has an original bond to the specified target. -/
theorem q1215_definition1214_isolated_geometry
    (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (K U : Finset M.Atom) :
    let J := K \ M.definition1214V hbond K U
    J ⊆ K ∧
      (∀ x ∈ J, ∀ y ∈ K, M.BondAdjacent x y → y ∈ J) ∧
      (∀ x ∈ J, ∀ y ∈ U, ¬ M.BondAdjacent x y) := by
  intro J
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩
  · intro x hx y hy edge
    obtain ⟨hxK, hxV⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hy, ?_⟩
    intro hyV
    obtain ⟨hyK, joined⟩ := (M.ud_mem_definition1214V hbond K U y).mp hyV
    have same : M.componentOfAtomIn K ⟨x, hxK⟩ = M.componentOfAtomIn K ⟨y, hyK⟩ := by
      unfold componentOfAtomIn
      exact congrArg (M.componentOfClass K)
        ((M.bondComponentMk_eq_iff K _ _).mpr (Relation.EqvGen.rel _ _ edge))
    rw [← same] at joined
    exact hxV ((M.ud_mem_definition1214V hbond K U x).mpr ⟨hxK, joined⟩)
  · intro x hx y hy edge
    obtain ⟨hxK, hxV⟩ := Finset.mem_sdiff.mp hx
    apply hxV
    apply (M.ud_mem_definition1214V hbond K U x).mpr
    refine ⟨hxK, ?_⟩
    have self := M.mem_componentOfAtomIn_self K ⟨x, hxK⟩
    rcases edge with ⟨e, via⟩ | ⟨e, via⟩
    · let bond : M.BondEdge := ⟨e, via.1⟩
      refine ⟨bond, (M.ud_mem_udBondsBetween hbond _ U bond).mpr (Or.inl ?_)⟩
      have first := hbond.eq_parentAtom_of_parentVia via
      have last := hbond.eq_childAtom_of_parentVia via
      exact ⟨first ▸ self, last ▸ hy⟩
    · let bond : M.BondEdge := ⟨e, via.1⟩
      refine ⟨bond, (M.ud_mem_udBondsBetween hbond _ U bond).mpr (Or.inr ?_)⟩
      have first := hbond.eq_parentAtom_of_parentVia via
      have last := hbond.eq_childAtom_of_parentVia via
      exact ⟨first ▸ hy, last ▸ self⟩

/-- In the actual Option 1 band, current isolated atoms are separated
from the surviving part of the full original upper-or-middle target. -/
theorem q1215_option1_isolated_current_geometry
    (M : RawIncidence) (C : M.Opt1Setup) (ordered : C.zetaD.Lt C.zetaU)
    (S : Finset M.Atom) (inside : S ⊆ C.band) :
    C.isolated ⊆ C.refinement.atomsAtThin C.zetaD ∧
      (∀ x ∈ C.isolated, ∀ y ∈ C.refinement.atomsAtThin C.zetaD,
        M.BondAdjacent x y → y ∈ C.isolated) ∧
      (∀ x ∈ S ∩ C.isolated,
        ∀ y ∈ S ∩ (C.refinement.atomsAtThin C.zetaU ∪
          C.refinement.atomsThinIoo C.zetaD C.zetaU), ¬ M.BondAdjacent x y) := by
  obtain ⟨subset, closed, separated⟩ := q1215_definition1214_isolated_geometry M C.hbond
    (C.refinement.atomsAtThin C.zetaD) (C.refinement.atomsAtThin C.zetaU ∪ C.Ycomp)
  refine ⟨subset, closed, ?_⟩
  intro x hx y hy edge
  apply separated x (Finset.mem_inter.mp hx).2 y ?_ edge
  have inBand := inside (Finset.mem_inter.mp hy).1
  rcases Finset.mem_union.mp inBand with boundary | middle
  · rcases Finset.mem_union.mp boundary with upper | lower
    · exact Finset.mem_union_left _ upper
    · have lowerEq := (C.refinement.mem_atomsAtThin C.zetaD y).mp lower
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hy).2 with upper | middle
      · have upperEq := (C.refinement.mem_atomsAtThin C.zetaU y).mp upper
        have equal : C.zetaD = C.zetaU := lowerEq.2.symm.trans upperEq.2
        exact False.elim (ThinLayer.lt_irrefl _ (equal ▸ ordered))
      · have strict := (C.refinement.mem_atomsThinIoo C.zetaD C.zetaU y).mp middle
        rw [lowerEq.2] at strict
        exact False.elim (ThinLayer.lt_irrefl _ strict.2.1)
  · exact Finset.mem_union_right _ middle

/-- The actual free isolated output in the current Option 1 band pays
to the original lower components having no bond to upper or middle. -/
theorem q1215_actual_option1_isolated_components_le
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (C : data.incidence.Opt1Setup) (ordered : C.zetaD.Lt C.zetaU)
    (S : Finset data.incidence.Atom) (inside : S ⊆ C.band) :
    let A := S ∩ C.isolated
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      ∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4)).card ≤
      data.incidence.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) := by
  obtain ⟨subset, closed, separated⟩ := q1215_option1_isolated_current_geometry
    data.incidence C ordered S inside
  exact q1215_actual_current_free_isolated_components_le data wf regular S C.isolated
    (C.refinement.atomsAtThin C.zetaD)
    (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU)
    subset closed separated

end Boltzmann.Molecule.RawIncidence
