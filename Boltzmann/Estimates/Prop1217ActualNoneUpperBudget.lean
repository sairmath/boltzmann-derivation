module

public import Boltzmann.Estimates.Prop1217AttachedSourceComponentBudget
public import Boltzmann.Estimates.Prop1217ActualNoneInnerPrefix
public import Boltzmann.Molecule.Cutting.Prop1213YUpperAttachment
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeAttachments

/-!
# The original none selector pays the actual forest tail's Four budget

Each component of the original none-Y is attached to the original upper
fiber by its selected line. Transfer this actual bond attachment through
the same free-band output, then inject the forest tail's counted original
ambient components into upper components. Their count is finally bounded
by the original upper-fiber component count, without a final-count premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- On the actual none-band, every retained subset of original Y union
upper has its ambient full-component budget paid by original upper components. -/
theorem q1217_actual_none_full_component_budget
    (data : MoleculeData) (wf : data.WellFormed)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin data.layers.bounds) sel.zetaU
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let view := q1215_actual_output_thin_refinement data wf A true R
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    ∀ T : Finset free.incidence.Atom, T ⊆ nativeY ∪ view.atomsAtThin sel.zetaU →
      (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
        (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
          free.incidence.degreeIn Finset.univ a = 4) ∧
          free.incidence.toyBondComponentAtoms Finset.univ c ⊆ T)).card ≤
        data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) := by
  intro Y A free atoms view nativeY T inside
  let lower := layerSelectionLowestThin data.layers.bounds
  let hbond := wf.linePathWellFormed.bondOrientation
  let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
  have yInside : Y ⊆ A := by
    intro a selected
    have strict := (R.mem_atomsThinIio sel.zetaU a).mp
      (proposition1213Y_subset R hbond (data.layers.linesCrossingAt sel.layerBelow)
        sel.lineSet none sel.zetaU selected)
    exact (R.mem_atomsThinIcc lower sel.zetaU a).mpr
      ⟨strict.1, layerSelectionLowestThin_le _ _, ThinLayer.le_of_lt strict.2⟩
  have upperInside : R.atomsAtThin sel.zetaU ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (layerSelectionLowestThin_le _ _) (ThinLayer.le_refl _)
  have originalAttached (a : data.incidence.Atom) (member : a ∈ Y) :
      (data.incidence.udBondsBetween hbond (data.incidence.componentOfAtomIn Y ⟨a, member⟩)
        (R.atomsAtThin sel.zetaU)).Nonempty :=
    q1213_actual_Y_upper_attachment R wf.linePathWellFormed hbond empty ordered
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet none sel.zetaU
      (by intro z impossible; cases impossible)
      (fun _ selected => (Finset.mem_filter.mp selected).2) ⟨a, member⟩
  have upperEq : view.atomsAtThin sel.zetaU =
      Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ R.atomsAtThin sel.zetaU) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber data wf A true R empty sel.zetaU a
  have nativeAttached : ∀ a (member : a ∈ nativeY),
      (free.incidence.udBondsBetween native (free.incidence.componentOfAtomIn nativeY ⟨a, member⟩)
        (view.atomsAtThin sel.zetaU)).Nonempty := by
    rw [upperEq]
    exact q1215_actual_free_component_attachments data wf hbond A Y
      (R.atomsAtThin sel.zetaU) yInside upperInside originalAttached
  have upperCount : free.incidence.bondComponentNumber (view.atomsAtThin sel.zetaU) ≤
      data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) := by
    rw [upperEq]
    exact q1215_actual_free_region_component_count_le data wf A (R.atomsAtThin sel.zetaU) upperInside
  exact (q1217_contained_full_components_le_attached_base native nativeY
    (view.atomsAtThin sel.zetaU) T inside nativeAttached).trans upperCount

end Boltzmann.HardSphere
