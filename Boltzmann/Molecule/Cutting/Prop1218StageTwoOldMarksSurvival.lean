module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentBudget

/-!
# Old marked atoms through the original single-component suffix

The original region prefix removes its good closure. Its exact marked-set
formula is applied directly to that same cut in the cycle-entry whole
state. Each surviving old mark in the affected component shares its
post-cut component with a distinct new boundary mark. That component has
at least two marks and survives the already recorded single-component
suffix. Old components outside the affected one survive by the proved
component budget.

Consequently the final marked carrier is exactly the old marks outside
the closure together with the boundary atoms selected by the original
post-cut mark filter. All degrees use the actual whole states, including
segments through O atoms. No prefix, run or contact data is reselected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem oldMarks_prefix_markedSet
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    let L := U.lower ∩ S
    let B := M.proposition1218StageTwoGoodClosure S L data.region
    M.proposition1218StageTwoDegreeThree (S \ B) (L \ B) =
        (M.proposition1218StageTwoDegreeThree S L \ B) ∪
          M.proposition1218StageTwoOvBoundary S L B ∧
      ∀ q ∈ M.proposition1218StageTwoOvBoundary S L B, M.degreeIn S q = 4 := by
  let W := U.restrictTo S data.subset
  let L := U.lower ∩ S
  let B := M.proposition1218StageTwoGoodClosure S L data.region
  have currentForest : M.IsForestIn hbond W.lower :=
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have regionLower : data.region ⊆ L := data.selection.region.subsetLarge.trans
    (p1218_componentHull_subset S L _)
  have bLower : B ⊆ L := p1218_goodClosure_subset regionLower
  have nonempty : B.Nonempty := p1218_goodClosure_nonempty
    ⟨data.anchor, data.selection.anchor_mem⟩
  have connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin S B x y :=
    p1218_goodClosure_connected hpath data.selection.region.connected
  have noBottom : M.NoCBottomFixedEndIn S L := p1218_nextAnchor_noBottom htop hbottom
    (p1218_nextAnchor_of_initialSelection data.selection)
  have four : ∀ q ∈ M.proposition1218StageTwoOvBoundary S L B,
      M.degreeIn S q = 4 := by
    intro q member
    exact p1218_goodClosure_boundary_degree_four hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state W) noBottom ready member
  exact ⟨p1218_boundary_degreeThree_eq_of_old_four hpath hacyclic hreg hnoTwo
    currentForest currentNoReverse bLower nonempty connected four, four⟩

private theorem oldMarks_singles_degree
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    {a : M.Atom} (ha : a ∈ U.lower ∩ T) :
    M.degreeIn T a = M.degreeIn
      (S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region) a := by
  let P := S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region
  have trace : M.proposition1218StageTwoSingleComponentsTrace U
      (M.proposition1218StageTwoLargeCarrier U.state U.lower) P data.singles.steps T := by
    simpa only [data.prefixEnd] using data.singlesTrace
  have subset : P ⊆ U.state := Finset.sdiff_subset.trans data.subset
  have atStart : a ∈ U.lower ∩ P := Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp ha).1,
      p1218_singleComponentsTrace_remaining_subset trace (Finset.mem_inter.mp ha).2⟩
  exact (p1218_singleComponentsTrace_survivor hpath hno subset trace ha).2.2.1 a
    (p1218_lowerComponent_self atStart)

/-- Every original marked atom outside the same good closure survives the
actual D suffix. Inside the affected component it has a distinct new
boundary mark as a witness that its post-cut component has two marks. -/
theorem p1218_cycleRemoteCharge_oldMarks_survive
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) \
        M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region ⊆ T := by
  classical
  let L := U.lower ∩ S
  let B := M.proposition1218StageTwoGoodClosure S L data.region
  let C := M.proposition1218StageTwoLowerComponent S L data.anchor
  let P := S \ B
  let G := M.proposition1218StageTwoDegreeThree S L
  let Q := M.proposition1218StageTwoOvBoundary S L B
  let X := M.proposition1218StageTwoBoundaryComponent S L B
  have budget := p1218_cycleRemoteCharge_component_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  obtain ⟨markedSet, boundaryFour⟩ := oldMarks_prefix_markedSet hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have regionLower : data.region ⊆ L := data.selection.region.subsetLarge.trans
    (p1218_componentHull_subset S L _)
  have anchorLower : data.anchor ∈ L := regionLower data.selection.anchor_mem
  have bC : B ⊆ C := p1218_goodClosure_subset_component hpath currentNoReverse
    (p1218_initialSelection_subset_component data.selection)
  have nonempty : B.Nonempty := p1218_goodClosure_nonempty
    ⟨data.anchor, data.selection.anchor_mem⟩
  have cLower : C ⊆ L := p1218_lowerComponent_subset S L data.anchor
  have boundaryEq : Q = M.proposition1218StageTwoOvBoundary S C B :=
    p1218_ovBoundary_eq_componentBoundary hpath currentNoReverse bC
  have lowerP : U.lower ∩ P = L \ B := by
    ext a
    simp only [L, P, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have trace : M.proposition1218StageTwoSingleComponentsTrace U
      (M.proposition1218StageTwoLargeCarrier U.state U.lower) P data.singles.steps T := by
    simpa only [data.prefixEnd] using data.singlesTrace
  intro g member
  have oldMark := (Finset.mem_sdiff.mp member).1
  have gLower : g ∈ L := ((p1218_mem_stageTwoDegreeThree S L g).mp oldMark).1
  have gThree : M.degreeIn S g = 3 :=
    ((p1218_mem_stageTwoDegreeThree S L g).mp oldMark).2
  by_cases inC : g ∈ C
  · have gCB : g ∈ C \ B := Finset.mem_sdiff.mpr
      ⟨inC, (Finset.mem_sdiff.mp member).2⟩
    obtain ⟨q, boundary, gLocal⟩ := p1218_boundaryComponent_has_boundary hpath
      (p1218_lowerComponent_preconnected anchorLower) bC nonempty gCB
    have qQ : q ∈ Q := boundaryEq.symm ▸ boundary
    have carrier : C \ B ⊆ L \ B := by
      intro a ha
      exact Finset.mem_sdiff.mpr
        ⟨cLower (Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp ha).2⟩
    have gX : g ∈ X q := p1218_lowerComponent_mono (Finset.Subset.refl P) carrier q gLocal
    have qLB : q ∈ L \ B := p1218_stageTwoOvBoundary_subset S L B qQ
    have qX : q ∈ X q := p1218_boundaryComponent_self qLB
    have gPost : g ∈ M.proposition1218StageTwoDegreeThree P (L \ B) := by
      rw [markedSet]
      exact Finset.mem_union_left Q member
    have qPost : q ∈ M.proposition1218StageTwoDegreeThree P (L \ B) := by
      rw [markedSet]
      exact Finset.mem_union_right (G \ B) qQ
    have gMarked : g ∈ M.proposition1218StageTwoDegreeThree P (X q) :=
      (p1218_mem_stageTwoDegreeThree P (X q) g).mpr
        ⟨gX, ((p1218_mem_stageTwoDegreeThree P (L \ B) g).mp gPost).2⟩
    have qMarked : q ∈ M.proposition1218StageTwoDegreeThree P (X q) :=
      (p1218_mem_stageTwoDegreeThree P (X q) q).mpr
        ⟨qX, ((p1218_mem_stageTwoDegreeThree P (L \ B) q).mp qPost).2⟩
    have different : g ≠ q := by
      intro equal
      have four := boundaryFour q qQ
      have three : M.degreeIn S q = 3 := equal ▸ gThree
      omega
    have pairSubset : ({g, q} : Finset M.Atom) ⊆
        M.proposition1218StageTwoDegreeThree P (X q) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact gMarked
      · exact (Finset.mem_singleton.mp ha).symm ▸ qMarked
    have two : 2 ≤ (M.proposition1218StageTwoDegreeThree P (X q)).card := by
      have bound := Finset.card_le_card pairSubset
      have pairCard : ({g, q} : Finset M.Atom).card = 2 := by simp [different]
      omega
    have qF : q ∈ M.proposition1218StageTwoCycleBoundarySurvivors data := by
      change q ∈ Q.filter (fun q =>
        2 ≤ (M.proposition1218StageTwoDegreeThree P (X q)).card)
      exact Finset.mem_filter.mpr ⟨qQ, two⟩
    have qT := (budget.boundarySurvival q qQ).mpr qF
    have qFinal : q ∈ U.lower ∩ T := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp qLB).1).1, qT⟩
    have component := (p1218_singleComponentsTrace_survivor hpath hno
      (Finset.sdiff_subset.trans data.subset) trace qFinal).1
    rw [lowerP] at component
    have inFinal : g ∈ M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) q := by
      rw [component]
      exact gX
    exact (Finset.mem_inter.mp
      (p1218_lowerComponent_subset T (U.lower ∩ T) q inFinal)).2
  · exact budget.outside
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp gLower).2, inC⟩)

/-- Every boundary atom retained by the original post-J mark filter is
still degree three in the final whole state after the same D suffix. -/
theorem p1218_cycleRemoteCharge_boundarySurvivor_degreeThree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    ∀ q ∈ M.proposition1218StageTwoCycleBoundarySurvivors data, M.degreeIn T q = 3 := by
  classical
  let L := U.lower ∩ S
  let B := M.proposition1218StageTwoGoodClosure S L data.region
  let P := S \ B
  have budget := p1218_cycleRemoteCharge_component_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have markedSet := (oldMarks_prefix_markedSet hpath hacyclic hreg htop hbottom
    hnoTwo hbond forest hno data ready).1
  intro q member
  have boundary : q ∈ M.proposition1218StageTwoOvBoundary S L B :=
    (Finset.mem_filter.mp member).1
  have qT := (budget.boundarySurvival q boundary).mpr member
  have qLower : q ∈ U.lower := (Finset.mem_inter.mp
    (Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset S L B boundary)).1).1
  have postMark : q ∈ M.proposition1218StageTwoDegreeThree P (L \ B) := by
    rw [markedSet]
    exact Finset.mem_union_right _ boundary
  exact (oldMarks_singles_degree hpath hno data (Finset.mem_inter.mpr ⟨qLower, qT⟩)).trans
    ((p1218_mem_stageTwoDegreeThree P (L \ B) q).mp postMark).2

/-- The final marked carrier consists precisely of surviving original
marks and the boundary marks retained by the original post-cut filter.
The proof reads the original D and keeps the cycle-entry closure fixed. -/
theorem p1218_cycleRemoteCharge_final_markedSet
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoDegreeThree T (U.lower ∩ T) =
      (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) \
        M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region) ∪
      M.proposition1218StageTwoCycleBoundarySurvivors data := by
  classical
  let L := U.lower ∩ S
  let B := M.proposition1218StageTwoGoodClosure S L data.region
  let P := S \ B
  let G := M.proposition1218StageTwoDegreeThree S L
  let Q := M.proposition1218StageTwoOvBoundary S L B
  let F := M.proposition1218StageTwoCycleBoundarySurvivors data
  have budget := p1218_cycleRemoteCharge_component_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have markedSet := (oldMarks_prefix_markedSet hpath hacyclic hreg htop hbottom
    hnoTwo hbond forest hno data ready).1
  have oldSurvive := p1218_cycleRemoteCharge_oldMarks_survive hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have boundaryThree := p1218_cycleRemoteCharge_boundarySurvivor_degreeThree hpath hacyclic
    hreg htop hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have trace : M.proposition1218StageTwoSingleComponentsTrace U
      (M.proposition1218StageTwoLargeCarrier U.state U.lower) P data.singles.steps T := by
    simpa only [data.prefixEnd] using data.singlesTrace
  have finalSubset : T ⊆ P := p1218_singleComponentsTrace_remaining_subset trace
  have lowerP : U.lower ∩ P = L \ B := by
    ext a
    simp only [L, P, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  change M.proposition1218StageTwoDegreeThree T (U.lower ∩ T) = (G \ B) ∪ F
  ext a
  rw [p1218_mem_stageTwoDegreeThree, Finset.mem_union]
  constructor
  · rintro ⟨aLowerT, degree⟩
    have aLowerP : a ∈ L \ B := by
      rw [← lowerP]
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp aLowerT).1, finalSubset (Finset.mem_inter.mp aLowerT).2⟩
    have postDegree : M.degreeIn P a = 3 :=
      (oldMarks_singles_degree hpath hno data aLowerT).symm.trans degree
    have postMark : a ∈ M.proposition1218StageTwoDegreeThree P (L \ B) :=
      (p1218_mem_stageTwoDegreeThree P (L \ B) a).mpr ⟨aLowerP, postDegree⟩
    rw [markedSet] at postMark
    rcases Finset.mem_union.mp postMark with old | boundary
    · exact Or.inl old
    · exact Or.inr ((budget.boundarySurvival a boundary).mp (Finset.mem_inter.mp aLowerT).2)
  · rintro (old | boundary)
    · have aT := oldSurvive old
      have aLower : a ∈ U.lower := (Finset.mem_inter.mp
        ((p1218_mem_stageTwoDegreeThree S L a).mp (Finset.mem_sdiff.mp old).1).1).1
      have aLowerT : a ∈ U.lower ∩ T := Finset.mem_inter.mpr ⟨aLower, aT⟩
      have postMark : a ∈ M.proposition1218StageTwoDegreeThree P (L \ B) := by
        rw [markedSet]
        exact Finset.mem_union_left Q old
      exact ⟨aLowerT, (oldMarks_singles_degree hpath hno data aLowerT).trans
        ((p1218_mem_stageTwoDegreeThree P (L \ B) a).mp postMark).2⟩
    · have aQ : a ∈ Q := (Finset.mem_filter.mp boundary).1
      have aT := (budget.boundarySurvival a aQ).mpr boundary
      have aLower : a ∈ U.lower := (Finset.mem_inter.mp
        (Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset S L B aQ)).1).1
      exact ⟨Finset.mem_inter.mpr ⟨aLower, aT⟩, boundaryThree a boundary⟩

end Boltzmann.Molecule.RawIncidence
