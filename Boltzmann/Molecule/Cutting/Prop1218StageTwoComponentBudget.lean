module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentSets
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSingleSurvival
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCycleEntry

/-!
# Actual component balance after the original region and single-component cuts

The boundary is measured at the original cycle entry. Its surviving subset
is defined by at least two actual degree-three atoms in each whole post-J
component. The original D deletes precisely the one-mark components.
The source entry no-single condition prevents D from deleting unrelated
old components, and its fixed original large carrier protects everything
outside that carrier. Thus the original component count changes by one
minus the number of surviving boundary components, as in (13.10).

All components use surviving ordinary bonds and the actual lower carrier.
The good closure retains its existing restricted marked-seed convention.
No component bijection, count balance or potential inequality is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original full boundary atoms whose actual post-J component has at
least two whole-state degree-three atoms, before D is executed. -/
noncomputable def proposition1218StageTwoCycleBoundarySurvivors (M : RawIncidence)
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : Finset M.Atom := by
  classical
  let B := M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region
  exact (M.proposition1218StageTwoOvBoundary S (U.lower ∩ S) B).filter fun q =>
    2 ≤ (M.proposition1218StageTwoDegreeThree (S \ B)
      (M.proposition1218StageTwoBoundaryComponent S (U.lower ∩ S) B q)).card

/-- The mu of (13.10), defined from actual post-J marks, not from a desired
component difference or from a freely supplied counting parameter. -/
noncomputable def proposition1218StageTwoCycleMu (M : RawIncidence)
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : ℕ :=
  (M.proposition1218StageTwoCycleBoundarySurvivors data).card

/-- Structural and numerical consequences for the original selected
component and its unchanged J/D execution. Natural counts are balanced;
the subtraction in the paper formula is signed integer subtraction. -/
structure proposition1218StageTwoCycleComponentBudget (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : Prop where
  outside : S \ M.proposition1218StageTwoLowerComponent S (U.lower ∩ S)
    data.anchor ⊆ T
  boundarySurvival : ∀ q ∈ M.proposition1218StageTwoOvBoundary S (U.lower ∩ S)
      (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region),
    q ∈ T ↔ q ∈ M.proposition1218StageTwoCycleBoundarySurvivors data
  components : M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
    (M.proposition1218StageTwoLowerComponents S (U.lower ∩ S)).erase
        (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) data.anchor) ∪
      (M.proposition1218StageTwoCycleBoundarySurvivors data).image
        (M.proposition1218StageTwoBoundaryComponent S (U.lower ∩ S)
          (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region))
  naturalBalance : (M.proposition1218StageTwoLowerComponents S (U.lower ∩ S)).card +
    M.proposition1218StageTwoCycleMu data =
      (M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card + 1
  integerBalance :
    ((M.proposition1218StageTwoLowerComponents S (U.lower ∩ S)).card : ℤ) -
      ((M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card : ℤ) =
        1 - (M.proposition1218StageTwoCycleMu data : ℤ)

/-- The actual D cannot delete an old component outside the affected one:
inside H its old mark count was not one, and outside H it never acts. -/
private theorem p1218_cycle_component_outside
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower)) :
    S \ M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) data.anchor ⊆ T := by
  classical
  let W := U.restrictTo S data.subset
  let L := U.lower ∩ S
  let B := M.proposition1218StageTwoGoodClosure S L data.region
  let C := M.proposition1218StageTwoLowerComponent S L data.anchor
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  let P := S \ B
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have bC : B ⊆ C := p1218_goodClosure_subset_component hpath currentNoReverse
    (p1218_initialSelection_subset_component data.selection)
  have keep : S \ C ⊆ P := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
      fun hb => (Finset.mem_sdiff.mp hx).2 (bC hb)⟩
  have pS : P ⊆ S := Finset.sdiff_subset
  have pU : P ⊆ U.state := pS.trans data.subset
  have dtrace : M.proposition1218StageTwoSingleComponentsTrace U H P data.singles.steps T := by
    simpa only [data.prefixEnd] using data.singlesTrace
  have lowerEq : W.lower ∩ P = U.lower ∩ P := by
    ext x
    change (x ∈ U.lower ∩ S ∩ P ↔ x ∈ U.lower ∩ P)
    simp only [Finset.mem_inter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, pS hx.2⟩, hx.2⟩⟩
  intro x hx
  have xS := (Finset.mem_sdiff.mp hx).1
  have notC := (Finset.mem_sdiff.mp hx).2
  have xP := keep hx
  by_cases xH : x ∈ H
  · have xLower : x ∈ U.lower := p1218_componentHull_subset U.state U.lower _ xH
    have xL : x ∈ L := Finset.mem_inter.mpr ⟨xLower, xS⟩
    let K := M.proposition1218StageTwoLowerComponent S L x
    have outside (b : M.Atom) (hb : b ∈ K) : b ∈ L \ C := by
      refine Finset.mem_sdiff.mpr ⟨p1218_lowerComponent_subset S L x hb, ?_⟩
      intro inside
      have equal : K = C := p1218_lowerComponent_eq_of_overlap hb inside
      apply notC
      change x ∈ C
      rw [← equal]
      exact p1218_lowerComponent_self xL
    have sameComponent : M.proposition1218StageTwoLowerComponent P (U.lower ∩ P) x = K := by
      have same := p1218_component_outside_component hpath currentNoReverse pS keep
        (Finset.mem_sdiff.mpr ⟨xL, notC⟩)
      rw [lowerEq] at same
      exact same
    have degree (b : M.Atom) (hb : b ∈ K) : M.degreeIn P b = M.degreeIn S b :=
      p1218_component_outside_degree_sdiff hpath currentNoReverse bC (outside b hb)
    have marks : M.proposition1218StageTwoDegreeThree P K =
        M.proposition1218StageTwoDegreeThree S K := by
      ext b
      simp only [proposition1218StageTwoDegreeThree, Finset.mem_filter]
      exact ⟨fun hb => ⟨hb.1, (degree b hb.1) ▸ hb.2⟩,
        fun hb => ⟨hb.1, (degree b hb.1).symm ▸ hb.2⟩⟩
    have entry := noSingle x (Finset.mem_inter.mpr ⟨xH, xL⟩)
    have notOne : (M.proposition1218StageTwoDegreeThree P
        (M.proposition1218StageTwoLowerComponent P (U.lower ∩ P) x)).card ≠ 1 := by
      rw [sameComponent, marks]
      exact entry
    exact (p1218_singleComponentsTrace_survives_iff hpath hno pU dtrace
      (Finset.mem_inter.mpr ⟨xH, Finset.mem_inter.mpr ⟨xLower, xP⟩⟩)).mpr notOne
  · have outside := p1218_singleComponentsTrace_outside_largeCarrier dtrace
    have member : x ∈ P \ H := Finset.mem_sdiff.mpr ⟨xP, xH⟩
    rw [← outside] at member
    exact (Finset.mem_sdiff.mp member).1

/-- Source geometry and the unchanged single-component suffix give the
actual component formula (13.10). Its natural entry conditions are supplied
internally by the census-occurrence source consumer in the next module. -/
theorem p1218_cycleRemoteCharge_component_budget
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
    M.proposition1218StageTwoCycleComponentBudget U S steps T data := by
  classical
  let W := U.restrictTo S data.subset
  let L := U.lower ∩ S
  let B := M.proposition1218StageTwoGoodClosure S L data.region
  let C := M.proposition1218StageTwoLowerComponent S L data.anchor
  let P := S \ B
  let Q := M.proposition1218StageTwoOvBoundary S L B
  let X := M.proposition1218StageTwoBoundaryComponent S L B
  let F := M.proposition1218StageTwoCycleBoundarySurvivors data
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  have currentForest : M.IsForestIn hbond W.lower :=
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have aL : data.region ⊆ L := data.selection.region.subsetLarge.trans
    (p1218_componentHull_subset S L _)
  have anchorL : data.anchor ∈ L := aL data.selection.anchor_mem
  have bL : B ⊆ L := p1218_goodClosure_subset aL
  have bC : B ⊆ C := p1218_goodClosure_subset_component hpath currentNoReverse
    (p1218_initialSelection_subset_component data.selection)
  have bNonempty : B.Nonempty := p1218_goodClosure_nonempty
    ⟨data.anchor, data.selection.anchor_mem⟩
  have bConnected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin S B x y :=
    p1218_goodClosure_connected hpath data.selection.region.connected
  have cL : C ⊆ L := p1218_lowerComponent_subset S L data.anchor
  have cH : C ⊆ H := p1218_cycleRemoteCharge_component_subset_largeCarrier data cutsH
  have pS : P ⊆ S := Finset.sdiff_subset
  have pU : P ⊆ U.state := pS.trans data.subset
  have dtrace : M.proposition1218StageTwoSingleComponentsTrace U H P data.singles.steps T := by
    simpa only [data.prefixEnd] using data.singlesTrace
  have tP : T ⊆ P := p1218_singleComponentsTrace_remaining_subset dtrace
  have tS : T ⊆ S := tP.trans pS
  have lowerP : U.lower ∩ P = L \ B := by
    ext a
    simp only [L, P, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have lowerT : W.lower ∩ T = U.lower ∩ T := by
    ext a
    change (a ∈ U.lower ∩ S ∩ T ↔ a ∈ U.lower ∩ T)
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, tS h.2⟩, h.2⟩⟩
  have boundaryEq : Q = M.proposition1218StageTwoOvBoundary S C B :=
    p1218_ovBoundary_eq_componentBoundary hpath currentNoReverse bC
  have qC (q : M.Atom) (hq : q ∈ Q) : q ∈ C := by
    rw [boundaryEq] at hq
    exact (Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset S C B hq)).1
  have qLower (q : M.Atom) (hq : q ∈ Q) : q ∈ U.lower ∩ P := by
    rw [lowerP]
    exact p1218_stageTwoOvBoundary_subset S L B hq
  have noBottom : M.NoCBottomFixedEndIn S L := p1218_nextAnchor_noBottom htop hbottom
    (p1218_nextAnchor_of_initialSelection data.selection)
  have qThree (q : M.Atom) (hq : q ∈ Q) : M.degreeIn P q = 3 := by
    have four := p1218_goodClosure_boundary_degree_four hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state W) noBottom ready hq
    change M.degreeIn S q = 4 at four
    have law := p1218_boundary_degree_law hpath hacyclic hreg hnoTwo hbond
      currentForest currentNoReverse bL bNonempty bConnected
      (p1218_stageTwoOvBoundary_subset S L B hq)
    change M.degreeIn P q + (if q ∈ Q then 1 else 0) = M.degreeIn S q at law
    rw [ite_eq_left hq] at law
    omega
  have boundarySurvival (q : M.Atom) (hq : q ∈ Q) : q ∈ T ↔ q ∈ F := by
    have survives := p1218_singleComponentsTrace_survives_iff hpath hno pU dtrace
      (Finset.mem_inter.mpr ⟨cH (qC q hq), qLower q hq⟩)
    rw [lowerP] at survives
    change q ∈ T ↔ (M.proposition1218StageTwoDegreeThree P (X q)).card ≠ 1 at survives
    have marked : q ∈ M.proposition1218StageTwoDegreeThree P (X q) :=
      (p1218_mem_stageTwoDegreeThree P (X q) q).mpr
        ⟨p1218_boundaryComponent_self (p1218_stageTwoOvBoundary_subset S L B hq),
          qThree q hq⟩
    have positive := Finset.card_pos.mpr ⟨q, marked⟩
    change q ∈ T ↔ q ∈ Q.filter (fun q =>
      2 ≤ (M.proposition1218StageTwoDegreeThree P (X q)).card)
    rw [Finset.mem_filter]
    exact ⟨fun ht => ⟨hq, by have ne := survives.mp ht; omega⟩,
      fun h => survives.mpr (by omega)⟩
  have outside := p1218_cycle_component_outside hpath hno data noSingle
  have survivorComponent (a : M.Atom) (ha : a ∈ U.lower ∩ T) :
      M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a = X a := by
    have same := (p1218_singleComponentsTrace_survivor hpath hno pU dtrace ha).1
    rw [lowerP] at same
    exact same
  have imageEqual : (C ∩ T).image
      (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T)) = F.image X := by
    apply Finset.Subset.antisymm
    · intro K member
      obtain ⟨a, ha, equal⟩ := Finset.mem_image.mp member
      obtain ⟨aC, aT⟩ := Finset.mem_inter.mp ha
      have aLB : a ∈ L \ B := by
        rw [← lowerP]
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (cL aC)).1, tP aT⟩
      have aCB : a ∈ C \ B := Finset.mem_sdiff.mpr ⟨aC, (Finset.mem_sdiff.mp aLB).2⟩
      obtain ⟨q, hq, aq⟩ := p1218_boundaryComponent_has_boundary hpath
        (p1218_lowerComponent_preconnected anchorL) bC bNonempty aCB
      have qQ : q ∈ Q := boundaryEq.symm ▸ hq
      have carrier : C \ B ⊆ L \ B := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨cL (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      have aqGlobal : a ∈ X q := p1218_lowerComponent_mono
        (Finset.Subset.refl P) carrier q aq
      have sameOld : X a = X q := p1218_boundaryComponent_eq_of_mem aqGlobal
      have sameFinal : M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a = X q :=
        (survivorComponent a (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (cL aC)).1, aT⟩)).trans sameOld
      have qT : q ∈ T := by
        have inComponent : q ∈ M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a := by
          rw [sameFinal]
          exact p1218_boundaryComponent_self (p1218_stageTwoOvBoundary_subset S L B qQ)
        exact (Finset.mem_inter.mp (p1218_lowerComponent_subset T (U.lower ∩ T) a inComponent)).2
      exact Finset.mem_image.mpr ⟨q, (boundarySurvival q qQ).mp qT,
        sameFinal.symm.trans equal⟩
    · intro K member
      obtain ⟨q, hq, equal⟩ := Finset.mem_image.mp member
      have qQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      have qT := (boundarySurvival q qQ).mpr hq
      have qLowerT : q ∈ U.lower ∩ T := Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (qLower q qQ)).1, qT⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_inter.mpr ⟨qC q qQ, qT⟩,
        (survivorComponent q qLowerT).trans equal⟩
  have imageCard : (F.image X).card = F.card := by
    apply Finset.card_image_iff.mpr
    intro q hq r hr equal
    exact p1218_boundaryComponent_eq_imp_eq hpath hnoTwo hbond currentForest
      currentNoReverse bL bNonempty bConnected
      (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 equal
  have decomposition := p1218_lowerComponents_cut_decomposition hpath currentNoReverse
    anchorL tS outside
  rw [lowerT] at decomposition
  change M.proposition1218StageTwoLowerComponents T (U.lower ∩ T) =
    (M.proposition1218StageTwoLowerComponents S L).erase C ∪
      (C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))
    at decomposition
  rw [imageEqual] at decomposition
  have balanced := p1218_lowerComponents_cut_card hpath currentNoReverse anchorL tS outside
  rw [lowerT] at balanced
  change (M.proposition1218StageTwoLowerComponents S L).card +
    ((C ∩ T).image (M.proposition1218StageTwoLowerComponent T (U.lower ∩ T))).card =
      (M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card + 1 at balanced
  rw [imageEqual, imageCard] at balanced
  refine ⟨outside, boundarySurvival, decomposition, balanced, ?_⟩
  have integer : ((M.proposition1218StageTwoLowerComponents S L).card : ℤ) +
      (F.card : ℤ) = ((M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card : ℤ) + 1 := by
    exact_mod_cast balanced
  change ((M.proposition1218StageTwoLowerComponents S L).card : ℤ) -
    ((M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card : ℤ) = 1 - (F.card : ℤ)
  omega

end Boltzmann.Molecule.RawIncidence
