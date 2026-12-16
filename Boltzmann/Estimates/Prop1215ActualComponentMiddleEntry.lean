module

public import Boltzmann.Estimates.Prop1215ActualYMiddleEntry

/-!
# The middle-cut entry depends only on the actual selected components

The Definition 12.13 proof uses exactly two source properties of Y:
containment in the middle and closure under its original bonds. State this
implication for a literal component union so the unchanged original Y can
be transported through the actual free-band atom decoder. No recomputation
or replacement of Y on the output molecule is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Every middle atom on a maximal ov-segment incident to the selected union
belongs to Y, by actual thin convexity and its selected-component definition. -/
theorem q1215_middle_components_segment_closed
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {layers : LayerData M} (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower : Option (ThinLayer layers.bounds)) (upper : ThinLayer layers.bounds)
    (Y : Finset M.Atom) (selected : Y ⊆ layerSelectionMiddle R lower upper)
    (closed : ∀ a ∈ Y, ∀ b ∈ layerSelectionMiddle R lower upper, M.BondAdjacent a b → b ∈ Y)
    {a b : M.Atom} {e : M.Edge}
    (aY : a ∈ Y)
    (aSegment : a ∈ M.segmentAtoms e)
    (bMiddle : b ∈ layerSelectionMiddle R lower upper)
    (bSegment : b ∈ M.segmentAtoms e) :
    b ∈ Y := by
  have aMiddle := selected aY
  have convex := q1213_actual_middle_line_convex R path empty ordered lower upper
  have onLine (x : M.Atom) (member : x ∈ M.segmentAtoms e) : M.AtomOnLine x (M.lineOfEdge e) := by
    obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms e x).mp member
    exact ⟨p, owner, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  have connected := M.r105Remark105i path convex (M.lineOfEdge e)
    ⟨a, aMiddle⟩ ⟨b, bMiddle⟩ (onLine a aSegment) (onLine b bSegment)
  exact (M.opt1_mem_of_sameBondComponent closed connected).mp aY

/-- Cutting precisely the unselected middle components of the selected union
leaves all of Y present and every Y port without a fixed end. -/
theorem q1215_middle_components_cut_entry
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    {layers : LayerData M} (R : layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower : Option (ThinLayer layers.bounds)) (upper : ThinLayer layers.bounds)
    (Y : Finset M.Atom) (selected : Y ⊆ layerSelectionMiddle R lower upper)
    (closed : ∀ a ∈ Y, ∀ b ∈ layerSelectionMiddle R lower upper, M.BondAdjacent a b → b ∈ Y) :
    let S := Finset.univ \ (layerSelectionMiddle R lower upper \ Y)
    Y ⊆ S ∧ M.yfeNoFixedEndIn S (S ∩ Y) := by
  intro S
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
    exact bNotY (q1215_middle_components_segment_closed path R empty ordered lower upper Y selected closed inY (M.portAtom_mem_segmentAtoms p) bMiddle bSegment)

end Boltzmann.HardSphere
