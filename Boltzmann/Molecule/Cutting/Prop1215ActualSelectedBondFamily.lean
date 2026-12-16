module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedOriginalBondCount
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeSelectedBondFamily
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup

/-!
# The original selected bond family in the actual free thin band

Construct the original S3 bond family once, then lift that same injective
family to the canonical actual free closed band. Both literal ports and
both original endpoints are retained, and the native endpoints belong to
the canonical upper target and lower thin fiber. Source line attachment
continues to refer to the original selected line and actual original Y.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Original S3 injects into the same actual thin band's bonds with exact
port/endpoint readers and the canonical native upper/lower endpoint zones. -/
theorem q1215_actual_thin_selected_bond_family
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (lower : ThinLayer data.layers.bounds) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    let A := R.atomsThinIcc lower sel.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.zetaU Y
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∀ _ : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower sel.zetaU Y),
      ∃ original : {p : data.incidence.Line // p ∈ c1215S3 sel lower} ↪ data.incidence.BondEdge,
      ∃ lift : {p : data.incidence.Line // p ∈ c1215S3 sel lower} ↪ free.incidence.BondEdge,
        ∀ p,
          wf.linePathWellFormed.bondOrientation.parentAtom (original p) ∈ R.atomsAtThin sel.zetaU ∪ Y ∧
          wf.linePathWellFormed.bondOrientation.childAtom (original p) ∈ R.atomsAtThin lower ∧
          tc15AttachedTo data.incidence wf.linePathWellFormed.bondOrientation Y (original p) p.val ∧
          (ports (C.hbond.portOnSide (lift p) .bottom)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original p) .bottom ∧
          (ports (C.hbond.portOnSide (lift p) .top)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original p) .top ∧
          (atoms (C.hbond.parentAtom (lift p))).val = wf.linePathWellFormed.bondOrientation.parentAtom (original p) ∧
          (atoms (C.hbond.childAtom (lift p))).val = wf.linePathWellFormed.bondOrientation.childAtom (original p) ∧
          C.hbond.parentAtom (lift p) ∈ C.upTarget ∧
          C.hbond.childAtom (lift p) ∈ C.refinement.atomsAtThin C.zetaD := by
  intro Y A free C atoms ports geometry
  obtain ⟨original, originalSpec⟩ := q1215_actual_S3_original_bond_embedding wf.linePathWellFormed empty
    geometry.parentThin cap sel lower
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt geometry.zeta_lt)
  have upperInside : R.atomsAtThin sel.zetaU ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt geometry.zeta_lt) (ThinLayer.le_refl _)
  have yInside : Y ⊆ A := fun _ member =>
    R.atomsThinIoo_subset_atomsThinIcc lower sel.zetaU (geometry.ycomp_subset member)
  have parents : ∀ p, wf.linePathWellFormed.bondOrientation.parentAtom (original p) ∈ A := by
    intro p
    rcases Finset.mem_union.mp (originalSpec p).1 with upper | y
    · exact upperInside upper
    · exact yInside y
  have children : ∀ p, wf.linePathWellFormed.bondOrientation.childAtom (original p) ∈ A :=
    fun p => lowerInside (originalSpec p).2.1
  obtain ⟨lift, readers⟩ := q1215_actual_free_selected_bond_family data wf wf.linePathWellFormed.bondOrientation
    A original parents children
  refine ⟨original, lift, ?_⟩
  intro p
  obtain ⟨bottom, top, parent, child⟩ := readers p
  refine ⟨(originalSpec p).1, (originalSpec p).2.1, (originalSpec p).2.2,
    bottom, top, parent, child, ?_, ?_⟩
  · change C.hbond.parentAtom (lift p) ∈ C.refinement.atomsAtThin sel.zetaU ∪ C.Ycomp
    rcases Finset.mem_union.mp (originalSpec p).1 with upper | y
    · apply Finset.mem_union_left
      apply (q1215_actual_output_thin_fiber data wf A true R empty sel.zetaU _).mpr
      rw [parent]
      exact upper
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, parent.symm ▸ y⟩
  · apply (q1215_actual_output_thin_fiber data wf A true R empty lower _).mpr
    rw [child]
    exact (originalSpec p).2.1

end Boltzmann.Molecule.RawIncidence
