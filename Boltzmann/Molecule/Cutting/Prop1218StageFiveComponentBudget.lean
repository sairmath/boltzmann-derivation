module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveCycleOutside
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionClosure
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionReselect
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentSets

/-!
# Ordinary component balance on the same complete upper cycle

The original region prefix removes its exact good closure. Boundary atoms
of that closure have degree three in the actual post-prefix state. Its
recorded whole-component suffix preserves exactly the boundary components
with at least two marks. Unrelated original components remain unchanged.
These actual components yield the ordinary balance in (13.10).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original closure boundary atoms whose post-region component has at
least two actual marks, measured before the single-component suffix. -/
noncomputable def proposition1218StageFiveBoundarySurvivors (M : RawIncidence)
    (S A : Finset M.Atom) : Finset M.Atom := by
  classical
  let B := M.proposition1218StageTwoGoodClosure S S A
  exact (M.proposition1218StageTwoOvBoundary S S B).filter fun q =>
    2 ≤ (M.proposition1218StageTwoDegreeThree (S \ B)
      (M.proposition1218StageTwoBoundaryComponent S S B q)).card

/-- The given upper region prefix and given single-component suffix have
the exact ordinary component balance, with no component-count premise. -/
theorem p1218_stageFive_cycle_component_budget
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
    let C := M.proposition1218StageTwoLowerComponent S S a
    let F := M.proposition1218StageFiveBoundarySurvivors S A
    S \ C ⊆ T ∧
      (∀ q ∈ M.proposition1218StageTwoOvBoundary S S B, q ∈ T ↔ q ∈ F) ∧
      M.proposition1218StageTwoLowerComponents T T =
        (M.proposition1218StageTwoLowerComponents S S).erase C ∪
          F.image (M.proposition1218StageTwoBoundaryComponent S S B) ∧
      (M.proposition1218StageTwoLowerComponents S S).card + F.card =
        (M.proposition1218StageTwoLowerComponents T T).card + 1 := by
  classical
  let U : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union S, Finset.disjoint_empty_left S⟩
  let B := M.proposition1218StageTwoGoodClosure S S A
  let C := M.proposition1218StageTwoLowerComponent S S a
  let P := S \ B
  let Q := M.proposition1218StageTwoOvBoundary S S B
  let X := M.proposition1218StageTwoBoundaryComponent S S B
  let F := M.proposition1218StageFiveBoundarySurvivors S A
  let H := M.proposition1218StageTwoComponentHull S₀ S₀ seeds
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  have aS := (Finset.mem_inter.mp member).2
  have cS : C ⊆ S := p1218_lowerComponent_subset S S a
  have inside : A ⊆ S := region.trans cS
  have bS : B ⊆ S := p1218_goodClosure_subset inside
  have bC : B ⊆ C := p1218_goodClosure_subset_component path (U := U) noReverse region
  have bNonempty : B.Nonempty := p1218_goodClosure_nonempty nonempty
  have bConnected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin S B x y := p1218_goodClosure_connected path connected
  have cH : C ⊆ H := p1218_stageFive_currentComponent_subset_hull subset
    (Finset.mem_inter.mp member).1
  obtain ⟨prefixEnd, _, _, _⟩ := p1218_stageFive_regionRun_closure path acyclic regular
    top bottom noTwo hbond forest inside nonempty connected noTop terminal R start phases exhausted
  have dtrace : M.proposition1218StageFiveSingleComponentsTrace S₀ H P singleSteps T := by
    simpa only [prefixEnd] using singles
  have tP : T ⊆ P := p1218_stageFive_singleTrace_remaining_subset dtrace
  have tS : T ⊆ S := tP.trans Finset.sdiff_subset
  have boundaryEq : Q = M.proposition1218StageTwoOvBoundary S C B :=
    p1218_ovBoundary_eq_componentBoundary path (U := U) noReverse bC
  have qC (q : M.Atom) (hq : q ∈ Q) : q ∈ C := by
    rw [boundaryEq] at hq
    exact (Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset S C B hq)).1
  have qP (q : M.Atom) (hq : q ∈ Q) : q ∈ P :=
    p1218_stageTwoOvBoundary_subset S S B hq
  have qThree (q : M.Atom) (hq : q ∈ Q) : M.degreeIn P q = 3 := by
    have four := p1218_stageFive_goodClosure_boundary_four path acyclic regular top bottom
      noTop terminal hq
    have law := p1218_boundary_degree_law path acyclic regular noTwo hbond (U := U)
      forest noReverse bS bNonempty bConnected (qP q hq)
    change M.degreeIn P q + (if q ∈ Q then 1 else 0) = M.degreeIn S q at law
    rw [ite_eq_left hq] at law
    omega
  have boundarySurvival (q : M.Atom) (hq : q ∈ Q) : q ∈ T ↔ q ∈ F := by
    have survives := p1218_stageFive_singleTrace_survives_iff path dtrace
      (Finset.mem_inter.mpr ⟨cH (qC q hq), qP q hq⟩)
    change q ∈ T ↔ (M.proposition1218StageTwoDegreeThree P (X q)).card ≠ 1 at survives
    have marked : q ∈ M.proposition1218StageTwoDegreeThree P (X q) :=
      (p1218_mem_stageTwoDegreeThree P (X q) q).mpr
        ⟨p1218_boundaryComponent_self (qP q hq), qThree q hq⟩
    have positive := Finset.card_pos.mpr ⟨q, marked⟩
    change q ∈ T ↔ q ∈ Q.filter (fun q =>
      2 ≤ (M.proposition1218StageTwoDegreeThree P (X q)).card)
    rw [Finset.mem_filter]
    exact ⟨fun alive => ⟨hq, by have ne := survives.mp alive; omega⟩,
      fun h => survives.mpr (by omega)⟩
  have outside := p1218_stageFive_cycle_component_outside path region terminal noSingle phases singles
  have survivorComponent (b : M.Atom) (alive : b ∈ T) :
      M.proposition1218StageTwoLowerComponent T T b = X b :=
    (p1218_stageFive_singleTrace_survivor path dtrace alive).1
  have imageEqual : (C ∩ T).image (M.proposition1218StageTwoLowerComponent T T) = F.image X := by
    apply Finset.Subset.antisymm
    · intro K inImage
      obtain ⟨b, hb, equal⟩ := Finset.mem_image.mp inImage
      obtain ⟨inC, bT⟩ := Finset.mem_inter.mp hb
      have bCB : b ∈ C \ B := Finset.mem_sdiff.mpr ⟨inC, (Finset.mem_sdiff.mp (tP bT)).2⟩
      obtain ⟨q, hq, bq⟩ := p1218_boundaryComponent_has_boundary path
        (p1218_lowerComponent_preconnected aS) bC bNonempty bCB
      have qQ : q ∈ Q := boundaryEq.symm ▸ hq
      have carrier : C \ B ⊆ S \ B := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨cS (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      have bqGlobal : b ∈ X q := p1218_lowerComponent_mono (Finset.Subset.refl P) carrier q bq
      have sameOld : X b = X q := p1218_boundaryComponent_eq_of_mem bqGlobal
      have sameFinal : M.proposition1218StageTwoLowerComponent T T b = X q :=
        (survivorComponent b bT).trans sameOld
      have qT : q ∈ T := by
        have inComponent : q ∈ M.proposition1218StageTwoLowerComponent T T b := by
          rw [sameFinal]
          exact p1218_boundaryComponent_self (qP q qQ)
        exact p1218_lowerComponent_subset T T b inComponent
      exact Finset.mem_image.mpr ⟨q, (boundarySurvival q qQ).mp qT, sameFinal.symm.trans equal⟩
    · intro K inImage
      obtain ⟨q, hq, equal⟩ := Finset.mem_image.mp inImage
      have qQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      have qT := (boundarySurvival q qQ).mpr hq
      exact Finset.mem_image.mpr ⟨q, Finset.mem_inter.mpr ⟨qC q qQ, qT⟩,
        (survivorComponent q qT).trans equal⟩
  have imageCard : (F.image X).card = F.card := by
    apply Finset.card_image_iff.mpr
    intro q hq r hr equal
    exact p1218_boundaryComponent_eq_imp_eq path noTwo hbond (U := U) forest noReverse
      bS bNonempty bConnected (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 equal
  have decomposition := p1218_lowerComponents_cut_decomposition path (U := U) noReverse aS tS outside
  have balanced := p1218_lowerComponents_cut_card path (U := U) noReverse aS tS outside
  change M.proposition1218StageTwoLowerComponents T (S ∩ T) =
    (M.proposition1218StageTwoLowerComponents S S).erase C ∪
      (C ∩ T).image (M.proposition1218StageTwoLowerComponent T (S ∩ T)) at decomposition
  change (M.proposition1218StageTwoLowerComponents S S).card +
    ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T (S ∩ T))).card =
      (M.proposition1218StageTwoLowerComponents T (S ∩ T)).card + 1 at balanced
  rw [Finset.inter_eq_right.mpr tS, imageEqual] at decomposition
  rw [Finset.inter_eq_right.mpr tS, imageEqual, imageCard] at balanced
  exact ⟨outside, boundarySurvival, decomposition, balanced⟩

end Boltzmann.Molecule.RawIncidence
