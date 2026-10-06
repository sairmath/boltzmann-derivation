module

public import Boltzmann.Estimates.Prop1215ActualComponentMiddleEntry
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup

/-!
# The original selected Y has the same component meaning in the actual free band

Keep the existing free-band setup and its literal preimage of the original
Y. Actual thin readers transfer middle containment; genuine parent-bond
reflection for the convex closed band transfers component closure. The
Definition 12.13 adapter supplies both properties from the original Y.
No new Y is selected on the output molecule and no segment-zone record is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The literal free-band preimage of an original union of middle
components is still a union of the actual output middle components. -/
theorem q1215_actual_free_middle_components
    (data : MoleculeData) (wf : data.WellFormed)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (inside : Y ⊆ R.atomsThinIoo lower upper)
    (closed : ∀ a ∈ Y, ∀ b ∈ R.atomsThinIoo lower upper,
      data.incidence.BondAdjacent a b → b ∈ Y) :
    let free := generalCutOutputData data wf (R.atomsThinIcc lower upper) true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU ∧
      (∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
        free.incidence.BondAdjacent a b → b ∈ C.Ycomp) := by
  intro free C
  let A := R.atomsThinIcc lower upper
  let atoms := generalCutOutputAtomEquiv data wf A true
  have y (a : free.incidence.Atom) : a ∈ C.Ycomp ↔ (atoms a).val ∈ Y :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have middle (a : free.incidence.Atom) :
      a ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU ↔
        (atoms a).val ∈ R.atomsThinIoo lower upper := by
    simp only [LayerData.Refinement.mem_atomsThinIoo]
    change (a ∉ (∅ : Finset free.incidence.Atom) ∧
      lower.Lt (R.thinLayer (atoms a).val) ∧ (R.thinLayer (atoms a).val).Lt upper) ↔
      ((atoms a).val ∉ R.deleted ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
        (R.thinLayer (atoms a).val).Lt upper)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  constructor
  · intro a member
    exact (middle a).mpr (inside ((y a).mp member))
  · intro a selected b inMiddle adjacent
    apply (y b).mpr
    apply closed (atoms a).val ((y a).mp selected) (atoms b).val ((middle b).mp inMiddle)
    rcases adjacent with parent | child
    · exact Or.inl ((q1215_actual_free_convex_parent_iff data wf A convex a b).mp parent)
    · exact Or.inr ((q1215_actual_free_convex_parent_iff data wf A convex b a).mp child)

/-- The original literal Definition 12.13 Y supplies the actual output
component properties through the same existing free-band atom decoder. -/
theorem q1215_actual_free_original_Y_components
    (data : MoleculeData) (wf : data.WellFormed)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (crossingSet lineSet : Finset data.incidence.Line) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation crossingSet lineSet (some lower) upper
    let free := generalCutOutputData data wf (R.atomsThinIcc lower upper) true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU ∧
      (∀ a ∈ C.Ycomp, ∀ b ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU,
        free.incidence.BondAdjacent a b → b ∈ C.Ycomp) := by
  intro Y
  exact q1215_actual_free_middle_components data wf R empty ordered lower upper Y
    (proposition1213Y_subset R wf.linePathWellFormed.bondOrientation crossingSet lineSet (some lower) upper)
    (q1213_actual_Y_component_closed R wf.linePathWellFormed.bondOrientation crossingSet lineSet (some lower) upper)

end Boltzmann.HardSphere
