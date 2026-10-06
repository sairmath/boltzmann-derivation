module

public import Boltzmann.Molecule.Cutting.Prop1213YComponents
public import Boltzmann.Molecule.Cutting.Prop1213ActualThinLineConvex

/-!
# The actual Definition 12.13 Y is free after the middle-outside cut

Thin parent order makes the actual middle interval line convex. Two middle
atoms on one maximal ov-segment consequently lie in the same original bond
component. Since the literal Y selects whole middle components, the outside
cut misses every segment incident to Y. Fullness supplies the initial
no-fixed-port property; no segment-zone geometry is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every middle atom on a maximal ov-segment incident to the actual Y
belongs to Y, by actual thin convexity and its selected-component definition. -/
theorem q1215_actual_Y_middle_segment_closed
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {layers : LayerData M} (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (hbond : M.BondOrientationWellFormed) (crossingSet lineSet : Finset M.Line)
    (lower : Option (ThinLayer layers.bounds)) (upper : ThinLayer layers.bounds)
    {a b : M.Atom} {e : M.Edge}
    (aY : a ∈ proposition1213Y R hbond crossingSet lineSet lower upper)
    (aSegment : a ∈ M.segmentAtoms e)
    (bMiddle : b ∈ layerSelectionMiddle R lower upper)
    (bSegment : b ∈ M.segmentAtoms e) :
    b ∈ proposition1213Y R hbond crossingSet lineSet lower upper := by
  have aMiddle := proposition1213Y_subset R hbond crossingSet lineSet lower upper aY
  have convex := q1213_actual_middle_line_convex R path empty ordered lower upper
  have onLine (x : M.Atom) (member : x ∈ M.segmentAtoms e) : M.AtomOnLine x (M.lineOfEdge e) := by
    obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms e x).mp member
    exact ⟨p, owner, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  have connected := M.r105Remark105i path convex (M.lineOfEdge e)
    ⟨a, aMiddle⟩ ⟨b, bMiddle⟩ (onLine a aSegment) (onLine b bSegment)
  have closed := q1213_actual_Y_component_closed R hbond crossingSet lineSet lower upper
  exact (M.opt1_mem_of_sameBondComponent closed connected).mp aY

/-- Cutting precisely the unselected middle components of the actual Y
leaves all of Y present and every Y port without a fixed end. -/
theorem q1215_actual_Y_middle_cut_entry
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    {layers : LayerData M} (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (hbond : M.BondOrientationWellFormed) (crossingSet lineSet : Finset M.Line)
    (lower : Option (ThinLayer layers.bounds)) (upper : ThinLayer layers.bounds) :
    let Y := proposition1213Y R hbond crossingSet lineSet lower upper
    let S := Finset.univ \ (layerSelectionMiddle R lower upper \ Y)
    Y ⊆ S ∧ M.yfeNoFixedEndIn S (S ∩ Y) := by
  intro Y S
  constructor
  · intro a inY
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun removed => (Finset.mem_sdiff.mp removed).2 inY⟩
  · intro p member fixed
    have inY := (Finset.mem_inter.mp member).2
    have old : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
      rw [M.portForm_univ]
      exact M.isFull_iff_no_fixedEnd.mp full _
    obtain ⟨_, _, b, bSegment, bOld, absent⟩ := M.exists_cut_atom_of_mem_newlyFixedPortsAt
      (Finset.subset_univ S)
      ((M.mem_newlyFixedPortsAt Finset.univ S (M.portAtom p) p).mpr ⟨rfl, old, fixed⟩)
    have removed : b ∈ layerSelectionMiddle R lower upper \ Y := by
      by_contra notRemoved
      exact absent (Finset.mem_sdiff.mpr ⟨bOld, notRemoved⟩)
    obtain ⟨bMiddle, bNotY⟩ := Finset.mem_sdiff.mp removed
    exact bNotY (q1215_actual_Y_middle_segment_closed path R empty ordered hbond crossingSet
      lineSet lower upper inY (M.portAtom_mem_segmentAtoms p) bMiddle bSegment)

end Boltzmann.HardSphere
