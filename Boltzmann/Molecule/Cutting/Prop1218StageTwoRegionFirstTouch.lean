module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRemoteCharge

/-!
# A whole segment first touched by a region prefix is touched in the region

The segment may contain arbitrary intermediate O atoms. Its chronological
first cut is read from the original Run and its actual region actions.
If that cut meets the segment outside A, the untouched attachment component
still has its entry degrees. This excludes an outside cleanup. An outside
pair partner identifies the same attachment segment, so the selected A atom
of that pair also lies on the segment.

The statement requires neither an exhausted region nor a canonical current
state. It does not choose another run, first-contact assignment or partner.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual first cut of any old intact segment meeting A cuts at least
one A atom on that same whole segment. The original lower partner domain
and the original chronological first-touch data are retained. -/
theorem p1218_region_firstTouch_meets_region
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {e : M.Edge} (oldIntact : M.SegmentIntact U.state e)
    (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (actions : ∀ sa ∈ R.steps,
      M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    {before after : List (Finset M.Atom × Finset M.Atom)}
    {sa : Finset M.Atom × Finset M.Atom}
    (pieces : R.steps = before ++ sa :: after)
    (untouched : ∀ sb ∈ before, Disjoint sb.2 (M.segmentAtoms e))
    (state : sa.1 = M.proposition1217Remaining R.start before)
    (intact : M.SegmentIntact sa.1 e)
    (touch : (sa.2 ∩ M.segmentAtoms e).Nonempty) :
    (sa.2 ∩ A ∩ M.segmentAtoms e).Nonempty := by
  classical
  have nonempty : A.Nonempty := by
    obtain ⟨a, member, _⟩ := meets
    exact ⟨a, member⟩
  have recorded : sa ∈ R.steps := by
    rw [pieces]
    exact List.mem_append_right _ List.mem_cons_self
  have subset : sa.1 ⊆ U.state := by
    rw [state, start]
    exact p1218_remaining_subset _ _
  have boundary {q : M.Atom} (lower : q ∈ U.lower) (outside : q ∉ A)
      (segment : q ∈ M.segmentAtoms e) :
      q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A := by
    obtain ⟨a, selected, onSegment⟩ := meets
    have different : q ≠ a := by
      intro equal
      exact outside (equal.symm ▸ selected)
    exact (p1218_mem_stageTwoOvBoundary U.state U.lower A q).mpr
      ⟨Finset.mem_sdiff.mpr ⟨lower, outside⟩, a, selected,
        M.ovParentIn_or_of_common_segment hpath oldIntact segment onSegment different⟩
  have degreeAt {q : M.Atom}
      (atBoundary : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
      (segment : q ∈ M.segmentAtoms e) :
      M.degreeIn sa.1 q = M.degreeIn U.state q :=
    p1218_remoteComponent_degree_at_firstTouch hpath hreg hnoTwo hbond forest hno
      hA nonempty connected ready atBoundary oldIntact segment meets R start actions
      pieces untouched state intact (p1218_boundaryComponent_self
        (p1218_stageTwoOvBoundary_subset U.state U.lower A atBoundary))
  have source := actions sa recorded
  generalize cutEq : sa.2 = cutSet at source
  rw [cutEq] at touch
  cases source with
  | @single m selected _ _ _ _ =>
      obtain ⟨a, member⟩ := touch
      obtain ⟨cut, segment⟩ := Finset.mem_inter.mp member
      have mSegment : m ∈ M.segmentAtoms e := Finset.mem_singleton.mp cut ▸ segment
      exact ⟨m, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨by simp, selected⟩, mSegment⟩⟩
  | @pair m k selected _ partner _ _ _ adjacent _ =>
      obtain ⟨a, member⟩ := touch
      obtain ⟨cut, segment⟩ := Finset.mem_inter.mp member
      rcases Finset.mem_insert.mp cut with equal | cut
      · have mSegment : m ∈ M.segmentAtoms e := equal ▸ segment
        exact ⟨m, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨by simp, selected⟩, mSegment⟩⟩
      · have kSegment : k ∈ M.segmentAtoms e := Finset.mem_singleton.mp cut ▸ segment
        by_cases inRegion : k ∈ A
        · exact ⟨k, Finset.mem_inter.mpr
            ⟨Finset.mem_inter.mpr ⟨by simp, inRegion⟩, kSegment⟩⟩
        · have atBoundary := boundary (Finset.mem_inter.mp partner).1 inRegion kSegment
          have attachment := p1218_remoteComponent_ovAdjacent_attachment hpath hnoTwo
            hbond forest hno hA nonempty connected atBoundary oldIntact kSegment meets
            subset (p1218_boundaryComponent_self
              (p1218_stageTwoOvBoundary_subset U.state U.lower A atBoundary)) selected adjacent
          exact ⟨m, Finset.mem_inter.mpr
            ⟨Finset.mem_inter.mpr ⟨by simp, selected⟩, attachment.2⟩⟩
  | @cleanup m member degree _ =>
      obtain ⟨a, touching⟩ := touch
      obtain ⟨cut, segment⟩ := Finset.mem_inter.mp touching
      have mSegment : m ∈ M.segmentAtoms e := Finset.mem_singleton.mp cut ▸ segment
      by_cases selected : m ∈ A
      · exact ⟨m, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨by simp, selected⟩, mSegment⟩⟩
      · have lower := (Finset.mem_inter.mp member).1
        have atBoundary := boundary lower selected mSegment
        have same := degreeAt atBoundary mSegment
        exact False.elim (ready m lower (same.symm.trans degree))

end Boltzmann.Molecule.RawIncidence
