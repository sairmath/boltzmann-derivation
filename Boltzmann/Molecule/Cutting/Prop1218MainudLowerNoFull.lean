module

public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperLoop
public import Boltzmann.Molecule.Cutting.Prop1218LowerFinish

/-!
# MAINUD's surviving lower state has no full component

The original assumption that each full lower component meets upper is
used with its literal bond witnesses. A full component surviving inside
lower would equal an original lower component, and all of its incident
segments would still be intact. Its original connection to upper would
therefore force an upper atom to survive inside lower, a contradiction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Definition 13.12(ii) excludes every full component in any actual whole
state contained in the original lower carrier. The original connecting
bond, and not an assumed terminal degree, gives the contradiction. -/
theorem p1218_mainud_lower_fullComponents_empty
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ U.lower) :
    M.p1218_fullLowerComponents S S = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C member
  obtain ⟨component, full⟩ := Finset.mem_filter.mp member
  obtain ⟨a, alive, current⟩ := (p1218_mem_lowerComponents S S C).mp component
  have cInside : C ⊆ S := by
    rw [← current]
    exact p1218_lowerComponent_subset S S a
  have currentPost := p1218_lowerComponent_eq_postCutComponent (S := S) alive
  have postFull : M.r106IsFullIn S (M.postCutComponentOfAtomIn S S ⟨a, alive⟩) := by
    rw [← currentPost, current]
    exact full
  have currentRaw : M.componentOfAtomIn S ⟨a, alive⟩ = C := by
    rw [← p1218_postCutComponent_eq_of_postCutFull path top bottom postFull,
      ← currentPost, current]
  have rawFull : M.r106IsFullIn S (M.componentOfAtomIn S ⟨a, alive⟩) := by
    rw [currentRaw]
    exact full
  have keep : S = U.lower ∩ S := (Finset.inter_eq_right.mpr inside).symm
  have original : M.componentOfAtomIn U.lower ⟨a, inside alive⟩ = C :=
    (p1218_full_layer_component_eq path top bottom keep rawFull).trans currentRaw
  have originalFull : M.r106IsFullIn U.state C :=
    M.r106_isFullIn_of_isFullIn_of_subset path regular top bottom
      (inside.trans (proposition1217_lower_subset_state U)) cInside full
  have fullClass : ∀ x ∈ M.componentOfClass U.lower
      (M.atomBondComponent U.lower ⟨a, inside alive⟩), M.degreeIn U.state x = 4 := by
    change M.r106IsFullIn U.state (M.componentOfAtomIn U.lower ⟨a, inside alive⟩)
    rw [original]
    exact originalFull
  obtain ⟨e, he⟩ := connected (M.atomBondComponent U.lower ⟨a, inside alive⟩) fullClass
  change e ∈ M.udIntactBondsBetween hbond U.state
    (M.componentOfAtomIn U.lower ⟨a, inside alive⟩) U.upper at he
  rw [original] at he
  obtain ⟨x, hx, y, hy, via⟩ := M.ud_bondBetween_of_mem_udIntactBondsBetween hbond he
  have endpoints := p1218_endpoints_mem_segmentAtoms via
  have intact : M.SegmentIntact S e.val :=
    M.r106_segmentIntact_of_isFullIn path top bottom full hx endpoints.1
  exact Finset.disjoint_left.mp U.disjoint_parts hy (inside (intact endpoints.2))

/-- Every surviving nonempty proper lower state has a degree-three
choice under the original connection assumption. This supplies the
actual singleton required by MAINUD (8), excluding the Stage 5 Four case. -/
theorem p1218_mainud_lower_degreeThree_exists
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S) (nonempty : S.Nonempty) :
    ∃ n ∈ S, M.degreeIn S n = 3 := by
  classical
  have empty := p1218_mainud_lower_fullComponents_empty path regular top bottom connected inside
  by_contra absent
  obtain ⟨n, member⟩ := nonempty
  have full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S S n) := by
    intro a ha
    have alive := p1218_lowerComponent_subset S S n ha
    exact (proper.2.1 a alive).resolve_left (fun degree => absent ⟨a, alive, degree⟩)
  have impossible : M.proposition1218StageTwoLowerComponent S S n ∈
      M.p1218_fullLowerComponents S S :=
    Finset.mem_filter.mpr ⟨(p1218_mem_lowerComponents S S _).mpr ⟨n, member, rfl⟩, full⟩
  rw [empty] at impossible
  exact Finset.notMem_empty _ impossible

end Boltzmann.Molecule.RawIncidence
