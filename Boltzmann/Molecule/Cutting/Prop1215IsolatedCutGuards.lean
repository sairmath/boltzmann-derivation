module

public import Boltzmann.Molecule.Cutting.Prop1215ActualOption1IsolatedGeometry
public import Boltzmann.Molecule.Cutting.Prop1215InnerSweepTwoReplay

/-!
# The isolated cut supplies both guards for the closing sweep

The isolated selection is a union of original lower-layer components.
Every descendant path from the lower boundary stays within that layer;
if it reaches an isolated atom, component closure forces its start to be
isolated too. Thus removing the isolated selection creates no new bottom
fixed end at a surviving lower atom. The upper-or-Y zone is disjoint from
the isolated selection, and its source segment closure preserves noTop.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- An original descendant path inside the actual band cannot run from
a nonisolated lower atom into an isolated lower component. -/
theorem q1215_isolated_of_lower_descendant
    (M : RawIncidence) (C : M.Opt1Setup)
    (ordered : ∀ a b : M.Atom, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {a b : M.Atom} (inLower : a ∈ C.refinement.atomsAtThin C.zetaD)
    (path : Relation.TransGen M.Parent a b) : b ∈ C.isolated → a ∈ C.isolated := by
  have closed := (q1215_definition1214_isolated_geometry M C.hbond
    (C.refinement.atomsAtThin C.zetaD) (C.refinement.atomsAtThin C.zetaU ∪ C.Ycomp)).2.1
  induction path with
  | single step =>
      intro isolated
      exact closed _ isolated _ inLower (Or.inr step)
  | tail earlier step ih =>
      intro isolated
      have previousLower := q1215_thin_lower_descendant_closed M C.refinement ordered
        C.zetaD C.zetaU whole inLower earlier
      exact ih (closed _ isolated _ previousLower (Or.inr step))

/-- Removing the actual isolated selection preserves the lower guard
from its source component closure, including all newly joined O paths. -/
theorem q1215_option1_lower_noBottom_after_isolated
    (M : RawIncidence) (path : M.LinePathWellFormed) (C : M.Opt1Setup)
    (ordered : ∀ a b : M.Atom, M.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (S : Finset M.Atom)
    (before : M.NoCBottomFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaD)) :
    M.NoCBottomFixedEndIn (S \ C.isolated)
      ((S \ C.isolated) ∩ C.refinement.atomsAtThin C.zetaD) := by
  intro p member kind side fixed
  obtain ⟨alive, lower⟩ := Finset.mem_inter.mp member
  obtain ⟨oldAlive, notIsolated⟩ := Finset.mem_sdiff.mp alive
  have old := before p (Finset.mem_inter.mpr ⟨oldAlive, lower⟩) kind side
  obtain ⟨b, bOld, absent, child, _, _, _⟩ :=
    M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset kind side alive old fixed
  have bIsolated : b ∈ C.isolated := by
    by_contra outside
    exact absent (Finset.mem_sdiff.mpr ⟨bOld, outside⟩)
  have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn child)
  exact notIsolated (q1215_isolated_of_lower_descendant M C ordered whole lower along bIsolated)

/-- The same original Option 1 geometry keeps both directional guards
after the isolated free block, so its exact remainder admits closing cleanup. -/
theorem q1215_option1_guards_after_isolated
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (C : M.Opt1Setup) (geometry : M.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (S : Finset M.Atom)
    (noTop : M.NoCTopFixedEndIn S (S ∩ C.upZone))
    (noBottom : M.NoCBottomFixedEndIn S (S ∩ C.refinement.atomsAtThin C.zetaD)) :
    M.NoCTopFixedEndIn (S \ C.isolated) ((S \ C.isolated) ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn (S \ C.isolated)
        ((S \ C.isolated) ∩ C.refinement.atomsAtThin C.zetaD) := by
  refine ⟨?_, q1215_option1_lower_noBottom_after_isolated M path C geometry.parentThin whole S noBottom⟩
  apply M.opt1NoCTop_off_zone path Finset.sdiff_subset geometry.topSegment ?_ noTop
  intro a zone alive
  refine Finset.mem_sdiff.mpr ⟨alive, ?_⟩
  intro isolated
  have lower := (Finset.mem_sdiff.mp isolated).1
  rcases Finset.mem_union.mp zone with inY | upper
  · exact (opt1_ycomp_not_mem_thin C geometry inY).2 lower
  · exact opt1_thin_disjoint C geometry lower upper

end Boltzmann.Molecule.RawIncidence
