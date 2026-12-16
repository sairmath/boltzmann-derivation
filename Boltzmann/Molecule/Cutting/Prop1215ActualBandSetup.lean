module

public import Boltzmann.Molecule.Cutting.Prop1215ActualOutputThinView
public import Boltzmann.Molecule.Cutting.Prop1215ActualOutputSegmentZones
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexV

/-!
# The original thin source constructs the actual free band's Option 1 setup

Use the output's actual physical layers, literal thin-index reader and
literal preimage of Y. Source convexity gives the exact V reader, hence
both the upper-or-Y and Y-or-V zones have exact original meanings. The
actual segment reader then transports both source directional segment
clauses to this same native setup. No native geometry is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The source setup uses the actual molecule's physical layers and its
already constructed thin refinement. -/
noncomputable def q1215_source_thin_setup
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom) :
    data.incidence.Opt1Setup where
  hbond := wf.linePathWellFormed.bondOrientation
  layers := data.layers
  refinement := R
  zetaD := lower
  zetaU := upper
  Ycomp := Y

/-- The actual free band carries its own canonical setup and the same
literal thin names, with Y read through the actual atom decoder. -/
noncomputable def q1215_actual_free_band_setup
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom) :
    (generalCutOutputData data wf (R.atomsThinIcc lower upper) true).incidence.Opt1Setup where
  hbond := (generalCutOutputData_wellFormed data wf (R.atomsThinIcc lower upper) true).linePathWellFormed.bondOrientation
  layers := (generalCutOutputData data wf (R.atomsThinIcc lower upper) true).layers
  refinement := q1215_actual_output_thin_refinement data wf (R.atomsThinIcc lower upper) true R
  zetaD := lower
  zetaU := upper
  Ycomp := Finset.univ.filter (fun a =>
    (generalCutOutputAtomEquiv data wf (R.atomsThinIcc lower upper) true a).val ∈ Y)

/-- Every geometric region used by the inner prefix has its original
source meaning on the actual free band's literal atom carrier. -/
theorem q1215_actual_free_band_setup_readers
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let native := q1215_actual_free_band_setup data wf R lower upper Y
    (∀ a : free.incidence.Atom, a ∈ native.upZone ↔ (atoms a).val ∈ source.upZone) ∧
    (∀ a : free.incidence.Atom, a ∈ native.downZone ↔ (atoms a).val ∈ source.downZone) ∧
    (∀ a : free.incidence.Atom, a ∈ native.outside ↔ (atoms a).val ∈ source.outside) ∧
    (∀ a : free.incidence.Atom, a ∈ native.isolated ↔ (atoms a).val ∈ source.isolated) ∧
    (∀ a : free.incidence.Atom, a ∈ native.Ycomp ↔ (atoms a).val ∈ Y) ∧
    (∀ a : free.incidence.Atom, a ∈ native.refinement.atomsThinIoo lower upper ↔
      (atoms a).val ∈ R.atomsThinIoo lower upper) := by
  intro source A free atoms native
  have y (a : free.incidence.Atom) : a ∈ native.Ycomp ↔ (atoms a).val ∈ Y := by
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have fiber (z : ThinLayer data.layers.bounds) (a : free.incidence.Atom) :
      a ∈ native.refinement.atomsAtThin z ↔ (atoms a).val ∈ R.atomsAtThin z :=
    q1215_actual_output_thin_fiber data wf A true R empty z a
  have middle (a : free.incidence.Atom) : a ∈ native.refinement.atomsThinIoo lower upper ↔
      (atoms a).val ∈ R.atomsThinIoo lower upper := by
    simp only [LayerData.Refinement.mem_atomsThinIoo]
    change (a ∉ (∅ : Finset free.incidence.Atom) ∧
      lower.Lt (R.thinLayer (atoms a).val) ∧ (R.thinLayer (atoms a).val).Lt upper) ↔
      ((atoms a).val ∉ R.deleted ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
        (R.thinLayer (atoms a).val).Lt upper)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt geometry.zeta_lt)
  have targetInside : R.atomsAtThin upper ∪ Y ⊆ A := by
    intro a member
    rcases Finset.mem_union.mp member with upperMember | inY
    · exact R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt geometry.zeta_lt)
        (ThinLayer.le_refl _) upperMember
    · have inMiddle := (R.mem_atomsThinIoo lower upper a).mp (geometry.ycomp_subset inY)
      exact (R.mem_atomsThinIcc lower upper a).mpr
        ⟨inMiddle.1, ThinLayer.le_of_lt inMiddle.2.1, ThinLayer.le_of_lt inMiddle.2.2⟩
  have lowerEq : native.refinement.atomsAtThin lower =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fiber lower a
  have targetEq : native.refinement.atomsAtThin upper ∪ native.Ycomp =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ Y) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fiber upper a, y a]
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty geometry.parentThin lower upper
  have v (a : free.incidence.Atom) : a ∈ native.bandV ↔ (atoms a).val ∈ source.bandV := by
    change a ∈ free.incidence.definition1214V native.hbond
      (native.refinement.atomsAtThin lower) (native.refinement.atomsAtThin upper ∪ native.Ycomp) ↔
      (atoms a).val ∈ data.incidence.definition1214V source.hbond
        (R.atomsAtThin lower) (R.atomsAtThin upper ∪ Y)
    rw [lowerEq, targetEq]
    exact q1215_actual_free_convex_definition1214V_iff data wf source.hbond A
      (R.atomsAtThin lower) (R.atomsAtThin upper ∪ Y) lowerInside targetInside convex a
  refine ⟨?_, ?_, ?_, ?_, y, middle⟩
  · intro a
    simp only [Opt1Setup.upZone, Finset.mem_union]
    change (a ∈ native.Ycomp ∨ a ∈ native.refinement.atomsAtThin upper) ↔
      ((atoms a).val ∈ Y ∨ (atoms a).val ∈ R.atomsAtThin upper)
    rw [y a, fiber upper a]
  · intro a
    simp only [Opt1Setup.downZone, Finset.mem_union]
    change (a ∈ native.Ycomp ∨ a ∈ native.bandV) ↔
      ((atoms a).val ∈ Y ∨ (atoms a).val ∈ source.bandV)
    rw [y a, v a]
  · intro a
    simp only [Opt1Setup.outside, Finset.mem_sdiff]
    change (a ∈ native.refinement.atomsThinIoo lower upper ∧ a ∉ native.Ycomp) ↔
      ((atoms a).val ∈ R.atomsThinIoo lower upper ∧ (atoms a).val ∉ Y)
    rw [middle a, y a]
  · intro a
    simp only [Opt1Setup.isolated, Finset.mem_sdiff]
    change (a ∈ native.refinement.atomsAtThin lower ∧ a ∉ native.bandV) ↔
      ((atoms a).val ∈ R.atomsAtThin lower ∧ (atoms a).val ∉ source.bandV)
    rw [fiber lower a, v a]

/-- Original source geometry constructs the same actual native band
geometry, fullness and whole-carrier interval needed by the inner prefix. -/
theorem q1215_actual_free_band_setup_source
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y)) :
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let native := q1215_actual_free_band_setup data wf R lower upper Y
    free.incidence.Opt1Geometry native ∧ free.IsFull ∧
      native.refinement.atomsThinIcc native.zetaD native.zetaU = Finset.univ := by
  intro A free native
  let atoms := generalCutOutputAtomEquiv data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨up, down, _outside, _isolated, y, middle⟩ :=
    q1215_actual_free_band_setup_readers data wf R empty lower upper Y geometry
  obtain ⟨nativeFull, _empty, parentOrder, whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R geometry.parentThin lower upper
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  refine ⟨⟨geometry.zeta_lt, ?_, ?_, ?_, parentOrder⟩, nativeFull, whole⟩
  · intro a member
    exact (middle a).mpr (geometry.ycomp_subset ((y a).mp member))
  · intro p member side a onSegment
    have sourceMember : data.incidence.portAtom (ports p).val ∈
        (q1215_source_thin_setup data wf R lower upper Y).upZone := by
      rw [owners p]
      exact (up (free.incidence.portAtom p)).mp member
    exact (up a).mpr (geometry.topSegment (ports p).val sourceMember
      ((sides p).symm.trans side) (q1215_actual_output_segment_atoms_original data wf A true p a onSegment))
  · intro p member side a onSegment
    have sourceMember : data.incidence.portAtom (ports p).val ∈
        (q1215_source_thin_setup data wf R lower upper Y).downZone := by
      rw [owners p]
      exact (down (free.incidence.portAtom p)).mp member
    exact (down a).mpr (geometry.bottomSegment (ports p).val sourceMember
      ((sides p).symm.trans side) (q1215_actual_output_segment_atoms_original data wf A true p a onSegment))

end Boltzmann.Molecule.RawIncidence
