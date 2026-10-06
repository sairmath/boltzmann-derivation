module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveComponentBudget
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveBoundaryMarked

/-!
# Exact old and new marks after the same upper component suffix

An old mark outside the original good closure either lies in an unrelated
original component or shares its post-prefix component with a distinct new
boundary mark. The first kind survives by exterior preservation; the second
kind has at least two marks and survives the actual component suffix.
The final marked set is precisely these old marks and the retained boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- On the same complete upper cycle, all old outside marks survive and
the final marked set is exactly those marks plus the retained new boundary. -/
theorem p1218_stageFive_cycle_marked_survival
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S₀ seeds S A T : Finset M.Atom} {a : M.Atom}
    {singleSteps : List (Finset M.Atom × Finset M.Atom)}
    (subset : S ⊆ S₀)
    (member : a ∈ M.proposition1218StageTwoComponentHull S₀ S₀ seeds ∩ S)
    (forest : M.IsForestIn hbond S)
    (region : A ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (nonempty : A.Nonempty)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds))
    (R : M.proposition1217Run) (start : R.start = S)
    (phases : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅)
    (singles : M.proposition1218StageFiveSingleComponentsTrace S₀
      (M.proposition1218StageTwoComponentHull S₀ S₀ seeds) R.remaining singleSteps T) :
    let B := M.proposition1218StageTwoGoodClosure S S A
    let G := M.proposition1218StageTwoDegreeThree S S
    let F := M.proposition1218StageFiveBoundarySurvivors S A
    G \ B ⊆ T ∧ (∀ q ∈ F, M.degreeIn T q = 3) ∧
      M.proposition1218StageTwoDegreeThree T T = (G \ B) ∪ F := by
  classical
  let B := M.proposition1218StageTwoGoodClosure S S A
  let C := M.proposition1218StageTwoLowerComponent S S a
  let P := S \ B
  let G := M.proposition1218StageTwoDegreeThree S S
  let Q := M.proposition1218StageTwoOvBoundary S S B
  let X := M.proposition1218StageTwoBoundaryComponent S S B
  let F := M.proposition1218StageFiveBoundarySurvivors S A
  let H := M.proposition1218StageTwoComponentHull S₀ S₀ seeds
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have aS := (Finset.mem_inter.mp member).2
  have cS : C ⊆ S := p1218_lowerComponent_subset S S a
  have inside : A ⊆ S := region.trans cS
  have bC : B ⊆ C := p1218_goodClosure_subset_component path (U := U) noReverse region
  have bNonempty : B.Nonempty := p1218_goodClosure_nonempty nonempty
  have boundaryEq : Q = M.proposition1218StageTwoOvBoundary S C B :=
    p1218_ovBoundary_eq_componentBoundary path (U := U) noReverse bC
  obtain ⟨outside, boundarySurvival, _, _⟩ := p1218_stageFive_cycle_component_budget path
    acyclic regular top bottom noTwo hbond subset member forest region connected nonempty
    noTop terminal noSingle R start phases exhausted singles
  obtain ⟨markedSet, boundaryFour, boundaryThree⟩ := p1218_stageFive_goodClosure_markedSet
    path acyclic regular top bottom noTwo hbond forest inside nonempty connected noTop terminal
  have prefixEnd := (p1218_stageFive_regionRun_closure path acyclic regular top bottom noTwo
    hbond forest inside nonempty connected noTop terminal R start phases exhausted).1
  have dtrace : M.proposition1218StageFiveSingleComponentsTrace S₀ H P singleSteps T := by
    simpa only [prefixEnd] using singles
  have finalSubset : T ⊆ P := p1218_stageFive_singleTrace_remaining_subset dtrace
  have finalDegree {b : M.Atom} (alive : b ∈ T) : M.degreeIn T b = M.degreeIn P b :=
    (p1218_stageFive_singleTrace_survivor path dtrace alive).2.2.1 b
      (p1218_lowerComponent_self (finalSubset alive))
  have oldSurvive : G \ B ⊆ T := by
    intro g old
    have original := (p1218_mem_stageTwoDegreeThree S S g).mp (Finset.mem_sdiff.mp old).1
    by_cases inC : g ∈ C
    · have gCB : g ∈ C \ B := Finset.mem_sdiff.mpr ⟨inC, (Finset.mem_sdiff.mp old).2⟩
      obtain ⟨q, boundary, gLocal⟩ := p1218_boundaryComponent_has_boundary path
        (p1218_lowerComponent_preconnected aS) bC bNonempty gCB
      have qQ : q ∈ Q := boundaryEq.symm ▸ boundary
      have carrier : C \ B ⊆ S \ B := by
        intro b hb
        exact Finset.mem_sdiff.mpr ⟨cS (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
      have gX : g ∈ X q := p1218_lowerComponent_mono (Finset.Subset.refl P) carrier q gLocal
      have qP : q ∈ P := p1218_stageTwoOvBoundary_subset S S B qQ
      have qX : q ∈ X q := p1218_boundaryComponent_self qP
      have gPost : g ∈ M.proposition1218StageTwoDegreeThree P P := by
        rw [markedSet]
        exact Finset.mem_union_left Q old
      have gMarked : g ∈ M.proposition1218StageTwoDegreeThree P (X q) :=
        (p1218_mem_stageTwoDegreeThree P (X q) g).mpr
          ⟨gX, ((p1218_mem_stageTwoDegreeThree P P g).mp gPost).2⟩
      have qMarked : q ∈ M.proposition1218StageTwoDegreeThree P (X q) :=
        (p1218_mem_stageTwoDegreeThree P (X q) q).mpr ⟨qX, boundaryThree q qQ⟩
      have different : g ≠ q := by
        intro equal
        have four := boundaryFour q qQ
        have three : M.degreeIn S q = 3 := equal ▸ original.2
        omega
      have pairSubset : ({g, q} : Finset M.Atom) ⊆
          M.proposition1218StageTwoDegreeThree P (X q) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact gMarked
        · exact (Finset.mem_singleton.mp hb).symm ▸ qMarked
      have two : 2 ≤ (M.proposition1218StageTwoDegreeThree P (X q)).card := by
        have bound := Finset.card_le_card pairSubset
        have pairCard : ({g, q} : Finset M.Atom).card = 2 := by simp [different]
        omega
      have qF : q ∈ F := Finset.mem_filter.mpr ⟨qQ, two⟩
      have qT := (boundarySurvival q qQ).mpr qF
      have component := (p1218_stageFive_singleTrace_survivor path dtrace qT).1
      have inFinal : g ∈ M.proposition1218StageTwoLowerComponent T T q := by
        rw [component]
        exact gX
      exact p1218_lowerComponent_subset T T q inFinal
    · exact outside (Finset.mem_sdiff.mpr ⟨original.1, inC⟩)
  have finalBoundaryThree : ∀ q ∈ F, M.degreeIn T q = 3 := by
    intro q inF
    have boundary : q ∈ Q := (Finset.mem_filter.mp inF).1
    have alive := (boundarySurvival q boundary).mpr inF
    exact (finalDegree alive).trans (boundaryThree q boundary)
  refine ⟨oldSurvive, finalBoundaryThree, ?_⟩
  change M.proposition1218StageTwoDegreeThree T T = (G \ B) ∪ F
  ext b
  rw [p1218_mem_stageTwoDegreeThree, Finset.mem_union]
  constructor
  · rintro ⟨alive, degree⟩
    have postMark : b ∈ M.proposition1218StageTwoDegreeThree P P :=
      (p1218_mem_stageTwoDegreeThree P P b).mpr
        ⟨finalSubset alive, (finalDegree alive).symm.trans degree⟩
    rw [markedSet] at postMark
    rcases Finset.mem_union.mp postMark with old | boundary
    · exact Or.inl old
    · exact Or.inr ((boundarySurvival b boundary).mp alive)
  · rintro (old | boundary)
    · have alive := oldSurvive old
      have postMark : b ∈ M.proposition1218StageTwoDegreeThree P P := by
        rw [markedSet]
        exact Finset.mem_union_left Q old
      exact ⟨alive, (finalDegree alive).trans ((p1218_mem_stageTwoDegreeThree P P b).mp postMark).2⟩
    · have inQ : b ∈ Q := (Finset.mem_filter.mp boundary).1
      exact ⟨(boundarySurvival b inQ).mpr boundary, finalBoundaryThree b boundary⟩

end Boltzmann.Molecule.RawIncidence
