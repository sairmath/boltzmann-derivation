module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry

/-!
# The lower thin boundary keeps its DOWN guard through the inner sweep

In a molecule entirely contained in the chosen closed thin interval,
every descendant of a lower-boundary atom stays on the lower boundary.
Removing middle atoms therefore cannot create a bottom fixed end there.
A degree-two deletion on that boundary uses the original local erase
lemma; a deletion elsewhere uses descendant closure. This supplies the
isolated DOWN side condition through the actual degree-two sweep.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable (M : RawIncidence) {layers : LayerData M} (R : layers.Refinement)

/-- The actual closed band's lower thin layer is closed under all genuine
descendant paths, including paths through O-atoms. -/
theorem q1215_thin_lower_descendant_closed
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {a b : M.Atom} (member : a ∈ R.atomsAtThin lower)
    (path : Relation.TransGen M.Parent a b) : b ∈ R.atomsAtThin lower := by
  have all : b ∈ R.atomsThinIcc lower upper := whole.symm ▸ Finset.mem_univ b
  have low := (R.mem_atomsThinIcc lower upper b).mp all
  have aLayer := (R.mem_atomsAtThin lower a).mp member
  have descending := q1215_thin_parent_path_order M R ordered path
  rw [aLayer.2] at descending
  exact (R.mem_atomsAtThin lower b).mpr ⟨low.1, ThinLayer.le_antisymm descending low.2.1⟩

/-- Retaining the current lower boundary preserves its no-bottom-fixed
guard under any deletion outside that boundary. -/
theorem q1215_thin_lower_noBottom_of_retained
    (hpath : M.LinePathWellFormed)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S T : Finset M.Atom} (inside : T ⊆ S)
    (kept : ∀ a ∈ S ∩ R.atomsAtThin lower, a ∈ T)
    (before : M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower)) :
    M.NoCBottomFixedEndIn T (T ∩ R.atomsAtThin lower) := by
  intro p member kind side fixed
  obtain ⟨alive, boundary⟩ := Finset.mem_inter.mp member
  have old := before p (Finset.mem_inter.mpr ⟨inside alive, boundary⟩) kind side
  obtain ⟨b, bOld, absent, child, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom hpath inside kind side alive old fixed
  have path := M.precedes_of_ovParent hpath (M.ovParent_of_ovParentIn child)
  have inLower := q1215_thin_lower_descendant_closed M R ordered lower upper whole boundary path
  exact absent (kept b (Finset.mem_inter.mpr ⟨bOld, inLower⟩))

/-- From the full actual band, deleting the outside part of the open
middle derives the initial lower-boundary guard for the inner sweep. -/
theorem q1215_thin_lower_noBottom_after_middle
    (hpath : M.LinePathWellFormed) (full : M.IsFull)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ) (Y : Finset M.Atom) :
    let S := Finset.univ \ (R.atomsThinIoo lower upper \ Y)
    M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower) := by
  intro S
  apply q1215_thin_lower_noBottom_of_retained M R hpath ordered lower upper whole
    (Finset.subset_univ S)
  · intro a member
    have aLayer := (R.mem_atomsAtThin lower a).mp (Finset.mem_inter.mp member).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro removed
    have middle := (R.mem_atomsThinIoo lower upper a).mp (Finset.mem_sdiff.mp removed).1
    rw [aLayer.2] at middle
    exact ThinLayer.lt_irrefl _ middle.2.1
  · intro p _ _ _ fixed
    rw [M.portForm_univ] at fixed
    exact (M.isFull_iff_no_fixedEnd.mp full _ fixed)

/-- Every degree-two sweep deletion preserves the lower guard: the
local boundary erase lemma handles boundary atoms, and order handles all others. -/
theorem q1215_thin_lower_noBottom_erase_two
    (hpath : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer layers.bounds)
    (whole : R.atomsThinIcc lower upper = Finset.univ)
    {S : Finset M.Atom} {n : M.Atom} (alive : n ∈ S) (degree : M.degreeIn S n = 2)
    (before : M.NoCBottomFixedEndIn S (S ∩ R.atomsAtThin lower)) :
    M.NoCBottomFixedEndIn (S.erase n) (S.erase n ∩ R.atomsAtThin lower) := by
  by_cases inLower : n ∈ R.atomsAtThin lower
  · have kept := M.opt1NoCBottomFixedEndIn_erase hpath acyclic regular top bottom
      Finset.inter_subset_left (Finset.mem_inter.mpr ⟨alive, inLower⟩) degree before
    have equal : (S ∩ R.atomsAtThin lower).erase n = S.erase n ∩ R.atomsAtThin lower := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_inter, and_assoc]
    rw [equal] at kept
    exact kept
  · apply q1215_thin_lower_noBottom_of_retained M R hpath ordered lower upper whole
      (Finset.erase_subset n S) ?_ before
    intro a member
    obtain ⟨aS, aLower⟩ := Finset.mem_inter.mp member
    exact Finset.mem_erase.mpr ⟨fun equal => inLower (equal ▸ aLower), aS⟩

end Boltzmann.Molecule.RawIncidence
