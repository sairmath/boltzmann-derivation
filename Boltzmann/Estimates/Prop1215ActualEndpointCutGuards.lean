module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry

/-!
# Derive the actual endpoint guards directly from thin parent order

A cut strictly below the upper thin layer cannot create a C-top fixed end
there: a newly fixed top end would require a removed ov-parent, whose thin
layer cannot be lower. The dual argument protects C-bottom ends at the
lower layer. Applied to an actual full source and a subset of the open
middle band, these prove the printed endpoint guards directly, without
assuming the stronger all-port segment-zone clauses of Opt1Geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Removing atoms strictly below an upper fiber preserves its C-top guard,
using the actual newly-fixed-end ov-parent witness and thin parent order. -/
theorem q1215_cut_below_preserves_upper_noTop
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer layers.bounds) (S removed : Finset M.Atom)
    (inside : R.atomsAtThin upper ⊆ S)
    (below : removed ⊆ R.atomsThinIio upper)
    (noTop : M.NoCTopFixedEndIn S (R.atomsAtThin upper)) :
    M.NoCTopFixedEndIn (S \ removed) (R.atomsAtThin upper) := by
  intro p member kind side fixed
  have ownerLayer := ((R.mem_atomsAtThin upper (M.portAtom p)).mp member).2
  have retained : M.portAtom p ∈ S \ removed := by
    refine Finset.mem_sdiff.mpr ⟨inside member, ?_⟩
    intro gone
    have low := ((R.mem_atomsThinIio upper _).mp (below gone)).2
    rw [ownerLayer] at low
    exact ThinLayer.lt_irrefl _ low
  obtain ⟨a, oldMember, absent, parent, _, _, _⟩ :=
    M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset kind side retained
      (noTop p member kind side) fixed
  have gone : a ∈ removed := by
    by_contra notGone
    exact absent (Finset.mem_sdiff.mpr ⟨oldMember, notGone⟩)
  have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
  have mono := q1215_thin_parent_path_order M R ordered along
  have low := ((R.mem_atomsThinIio upper a).mp (below gone)).2
  rw [ownerLayer] at mono
  simp only [ThinLayer.Le, ThinLayer.Lt] at mono low
  omega

/-- Removing atoms strictly above a lower fiber preserves its C-bottom guard
by the actual newly-fixed-end ov-child witness. -/
theorem q1215_cut_above_preserves_lower_noBottom
    {M : RawIncidence} (path : M.LinePathWellFormed)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower : ThinLayer layers.bounds) (S removed : Finset M.Atom)
    (inside : R.atomsAtThin lower ⊆ S)
    (above : removed ⊆ R.atomsThinIoi lower)
    (noBottom : M.NoCBottomFixedEndIn S (R.atomsAtThin lower)) :
    M.NoCBottomFixedEndIn (S \ removed) (R.atomsAtThin lower) := by
  intro p member kind side fixed
  have ownerLayer := ((R.mem_atomsAtThin lower (M.portAtom p)).mp member).2
  have retained : M.portAtom p ∈ S \ removed := by
    refine Finset.mem_sdiff.mpr ⟨inside member, ?_⟩
    intro gone
    have high := ((R.mem_atomsThinIoi lower _).mp (above gone)).2
    rw [ownerLayer] at high
    exact ThinLayer.lt_irrefl _ high
  obtain ⟨a, oldMember, absent, parent, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset kind side retained
      (noBottom p member kind side) fixed
  have gone : a ∈ removed := by
    by_contra notGone
    exact absent (Finset.mem_sdiff.mpr ⟨oldMember, notGone⟩)
  have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
  have mono := q1215_thin_parent_path_order M R ordered along
  have high := ((R.mem_atomsThinIoi lower a).mp (above gone)).2
  rw [ownerLayer] at mono
  simp only [ThinLayer.Le, ThinLayer.Lt] at mono high
  omega

/-- For the actual full source, cutting ANY subset of the strict middle band
constructs both endpoint guards with no Opt1Geometry or guard assumption. -/
theorem q1215_actual_middle_cut_endpoint_guards
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    {layers : LayerData M} (R : layers.Refinement)
    (ordered : ∀ a b, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds) (removed : Finset M.Atom)
    (middle : removed ⊆ R.atomsThinIoo lower upper) :
    M.NoCTopFixedEndIn (Finset.univ \ removed) (R.atomsAtThin upper) ∧
      M.NoCBottomFixedEndIn (Finset.univ \ removed) (R.atomsAtThin lower) := by
  have noFixed (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  constructor
  · apply q1215_cut_below_preserves_upper_noTop path R ordered upper Finset.univ removed
      (Finset.subset_univ _)
    · intro a member
      have h := (R.mem_atomsThinIoo lower upper a).mp (middle member)
      exact (R.mem_atomsThinIio upper a).mpr ⟨h.1, h.2.2⟩
    · intro p _ _ _
      exact noFixed p
  · apply q1215_cut_above_preserves_lower_noBottom path R ordered lower Finset.univ removed
      (Finset.subset_univ _)
    · intro a member
      have h := (R.mem_atomsThinIoo lower upper a).mp (middle member)
      exact (R.mem_atomsThinIoi lower a).mpr ⟨h.1, h.2.1⟩
    · intro p _ _ _
      exact noFixed p

end Boltzmann.HardSphere
