module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryCharge

/-!
# Removing one lower component does not affect the others

In an actual upper/lower partition with no lower-to-upper parent edge,
atoms of one intact maximal segment in lower belong to one lower bond
component. A cut supported on the other lower components therefore leaves
every degree in a retained lower component unchanged. This is the local
independence needed for the sequential component cuts of Option 2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Lower atoms of one intact original maximal segment belong to the
same lower bond component, through bonds of that segment inside lower. -/
theorem q1215_lower_segment_same_component
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} (intact : M.SegmentIntact U.state e)
    {a b : M.AtomIn U.lower} (aSegment : a.val ∈ M.segmentAtoms e)
    (bSegment : b.val ∈ M.segmentAtoms e) : M.SameBondComponentWithin U.lower a b := by
  have labelled := p1218_boundary_lower_segment_connected path noReverse intact aSegment bSegment
  clear aSegment bSegment
  induction labelled with
  | rel a b adjacent =>
      obtain ⟨f, _, _, via⟩ := adjacent
      exact Relation.EqvGen.rel _ _ (via.elim (fun h => Or.inl ⟨f, h⟩) (fun h => Or.inr ⟨f, h⟩))
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ first last => exact Relation.EqvGen.trans _ _ _ first last

/-- An intact maximal segment cannot meet two distinct lower components. -/
theorem q1215_lower_components_segment_disjoint
    (path : M.LinePathWellFormed) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {c d : M.BondComponent U.lower} (different : c ≠ d)
    {a b : M.Atom} (aComponent : a ∈ M.componentOfClass U.lower c)
    (bComponent : b ∈ M.componentOfClass U.lower d)
    {e : M.Edge} (intact : M.SegmentIntact U.state e)
    (aSegment : a ∈ M.segmentAtoms e) (bSegment : b ∈ M.segmentAtoms e) : False := by
  obtain ⟨aLower, aClass⟩ := (M.mem_componentOfClass U.lower c a).mp aComponent
  obtain ⟨bLower, bClass⟩ := (M.mem_componentOfClass U.lower d b).mp bComponent
  have same := q1215_lower_segment_same_component path noReverse intact
    (a := ⟨a, aLower⟩) (b := ⟨b, bLower⟩) aSegment bSegment
  exact different (aClass.symm.trans (((M.bondComponentMk_eq_iff U.lower _ _).mpr same).trans bClass))

/-- Cutting any atoms of other lower components preserves every retained
component atom's actual whole-state degree. No selected-component degree
or assumed independence certificate is required. -/
theorem q1215_lower_component_degree_after_other_components
    (path : M.LinePathWellFormed) (regular : M.IsRegular) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (c : M.BondComponent U.lower) (B : Finset M.Atom) (inside : B ⊆ U.lower)
    (apart : Disjoint (M.componentOfClass U.lower c) B)
    {a : M.Atom} (member : a ∈ M.componentOfClass U.lower c) :
    M.degreeIn (U.state \ B) a = M.degreeIn U.state a := by
  classical
  have aLower := M.componentOfClass_subset U.lower c member
  have survives : a ∈ U.lower \ B :=
    Finset.mem_sdiff.mpr ⟨aLower, Finset.disjoint_left.mp apart member⟩
  apply p1218_boundary_degree_eq_of_not_mem path regular (proposition1217_lower_subset_state U) survives
  intro boundary
  obtain ⟨_, b, bCut, adjacent⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower B a).mp boundary
  obtain ⟨e, intact, aSegment, bSegment⟩ := p1218_boundary_ovAdjacent_segment adjacent
  have same := q1215_lower_segment_same_component path noReverse intact
    (a := ⟨a, aLower⟩) (b := ⟨b, inside bCut⟩) aSegment bSegment
  have aClass := ((M.mem_componentOfClass U.lower c a).mp member).2
  have bMember : b ∈ M.componentOfClass U.lower c :=
    (M.mem_componentOfClass U.lower c b).mpr
      ⟨inside bCut, ((M.bondComponentMk_eq_iff U.lower _ _).mpr same).symm.trans aClass⟩
  exact Finset.disjoint_left.mp apart bMember bCut

end Boltzmann.HardSphere
