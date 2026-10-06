module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentBoundary
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeSelectedBondFamily
public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup

/-!
# Literal lifting of a specified good original bond family

The original embedding is a parameter. Each of its specified bonds is
lifted through the actual free band with both literal ports and endpoints.
Its specified original counted lower component transports to a native
counted lower component by exact boundary equality. No original bond is
reselected, no source family is identified with an independent choice, and
no Opt1Geometry premise is used: actual thin order and Y containment suffice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Lift the supplied original good family, preserving its literal ports,
endpoints, native upper target and counted native lower components. -/
theorem q1215_actual_ordered_given_good_bond_family
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    {ι : Type} (original : ι ↪ data.incidence.BondEdge)
    (parents : ∀ i, wf.linePathWellFormed.bondOrientation.parentAtom (original i) ∈ R.atomsAtThin upper ∪ Y)
    (counted : ∀ i, ∃ c : data.incidence.BondComponent (R.atomsAtThin lower),
      wf.linePathWellFormed.bondOrientation.childAtom (original i) ∈ data.incidence.componentOfClass (R.atomsAtThin lower) c ∧
      2 ≤ (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfClass (R.atomsAtThin lower) c)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)).card) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∃ lift : ι ↪ free.incidence.BondEdge, ∀ i,
      (ports (C.hbond.portOnSide (lift i) .bottom)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original i) .bottom ∧
      (ports (C.hbond.portOnSide (lift i) .top)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original i) .top ∧
      (atoms (C.hbond.parentAtom (lift i))).val = wf.linePathWellFormed.bondOrientation.parentAtom (original i) ∧
      (atoms (C.hbond.childAtom (lift i))).val = wf.linePathWellFormed.bondOrientation.childAtom (original i) ∧
      C.hbond.parentAtom (lift i) ∈ C.upTarget ∧
      ∃ c : free.incidence.BondComponent (C.refinement.atomsAtThin C.zetaD),
        C.hbond.childAtom (lift i) ∈ free.incidence.componentOfClass (C.refinement.atomsAtThin C.zetaD) c ∧
        2 ≤ (free.incidence.udBondsBetween C.hbond
          (free.incidence.componentOfClass (C.refinement.atomsAtThin C.zetaD) c)
          (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU)).card := by
  intro A free C atoms ports
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt zetaOrdered)
  have upperInside : R.atomsAtThin upper ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt zetaOrdered) (ThinLayer.le_refl _)
  have middleInside : R.atomsThinIoo lower upper ⊆ A := R.atomsThinIoo_subset_atomsThinIcc lower upper
  have yInside : Y ⊆ A := yMiddle.trans middleInside
  have parentInside : ∀ i, wf.linePathWellFormed.bondOrientation.parentAtom (original i) ∈ A :=
    fun i => Finset.union_subset upperInside yInside (parents i)
  have childInside : ∀ i, wf.linePathWellFormed.bondOrientation.childAtom (original i) ∈ A := by
    intro i
    obtain ⟨c, child, _⟩ := counted i
    exact lowerInside (data.incidence.componentOfClass_subset _ c child)
  obtain ⟨lift, readers⟩ := q1215_actual_free_selected_bond_family data wf wf.linePathWellFormed.bondOrientation
    A original parentInside childInside
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have yReader (a : free.incidence.Atom) : a ∈ C.Ycomp ↔ (atoms a).val ∈ Y :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have middleReader (a : free.incidence.Atom) :
      a ∈ C.refinement.atomsThinIoo C.zetaD C.zetaU ↔
        (atoms a).val ∈ R.atomsThinIoo lower upper := by
    simp only [LayerData.Refinement.mem_atomsThinIoo]
    change (a ∉ (∅ : Finset free.incidence.Atom) ∧
      lower.Lt (R.thinLayer (atoms a).val) ∧ (R.thinLayer (atoms a).val).Lt upper) ↔
      ((atoms a).val ∉ R.deleted ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
        (R.thinLayer (atoms a).val).Lt upper)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have lowerEq : C.refinement.atomsAtThin C.zetaD =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber data wf A true R empty lower a
  have targetEq : C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr (q1215_actual_output_thin_fiber data wf A true R empty upper a) (middleReader a)
  refine ⟨lift, ?_⟩
  intro i
  obtain ⟨bottom, top, parent, child⟩ := readers i
  refine ⟨bottom, top, parent, child, ?_, ?_⟩
  · change C.hbond.parentAtom (lift i) ∈ C.refinement.atomsAtThin upper ∪ C.Ycomp
    rcases Finset.mem_union.mp (parents i) with upperMem | yMem
    · exact Finset.mem_union_left _ ((q1215_actual_output_thin_fiber data wf A true R empty upper _).mpr
        (parent.symm ▸ upperMem))
    · exact Finset.mem_union_right _ ((yReader _).mpr (parent.symm ▸ yMem))
  · obtain ⟨c, childOriginal, countOriginal⟩ := counted i
    have transport := q1215_actual_free_component_boundary_reader data wf wf.linePathWellFormed.bondOrientation A
      (R.atomsAtThin lower) (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) lowerInside
      (Finset.union_subset upperInside middleInside) convex c
    change ∃ d : free.incidence.BondComponent (Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower)),
      (∀ a, a ∈ free.incidence.componentOfClass _ d ↔
        (atoms a).val ∈ data.incidence.componentOfClass (R.atomsAtThin lower) c) ∧
      (free.incidence.udBondsBetween C.hbond (free.incidence.componentOfClass _ d)
        (Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper))).card = _ at transport
    rw [← lowerEq, ← targetEq] at transport
    obtain ⟨d, members, countEq⟩ := transport
    refine ⟨d, (members _).mpr (child.symm ▸ childOriginal), ?_⟩
    rw [countEq]
    exact countOriginal

end Boltzmann.HardSphere
