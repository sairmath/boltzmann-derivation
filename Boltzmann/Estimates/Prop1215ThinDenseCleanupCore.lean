module

public import Boltzmann.Estimates.Prop1215ThinSelectedGoodBondCore
public import Boltzmann.Estimates.Prop1215OriginalSelectorFreePrefix
public import Boltzmann.Estimates.Prop1215OriginalSelectorStrongCleanup
public import Boltzmann.Estimates.Prop1215OriginalSelectorCountedCleanup
public import Boltzmann.Estimates.Prop1215ActualBoundaryGoodBondSurvival
public import Boltzmann.Estimates.Prop1215ActualBoundaryGoodDensity
public import Boltzmann.Estimates.Prop1215OriginalSelectionDenseCleanup

/-!
# The actual Option 1 cleanup from the thin counting inputs

Reuse the same four-block free-band prefix, zero-Four strong cleanup,
original G transport and intact-bond transport. The source unique upper
attachment is an explicit geometric input, supplied by the actual half Y
lemma at the caller. The original S3 family from the thin counting core
survives this same cleanup with its printed eight-tenths density.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

section Prop1215OriginalSelectorFreePrefix

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

theorem q1215Thin_q1215_original_selector_free_canonical_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1215ThinUpper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (upperEq : upper = sel.zetaU) (zetaOrdered : lower.Lt upper)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) upper)
    (uniqueSource : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation
      Y (R.atomsAtThin upper))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let S₀ := Finset.univ \ C.outside
    let boundary := C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun boundary S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun boundary (S \ C.isolated) closingCuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S₀ ∧
      sweep.start = S₀ ∧ sweep.remaining = S ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S₀ cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧ sweep.fourCount = 0 ∧
      isolated.start = S ∧ isolated.remaining = S \ C.isolated ∧
      closing.start = S \ C.isolated ∧ closing.remaining = T ∧
      closing.steps = M.proposition1218DegreeTwoSteps (S \ C.isolated) closingCuts ∧
      (∀ sa ∈ closing.steps, M.PieceIsTwo sa.1 sa.2) ∧ closing.fourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = T ∧
      P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps ∧
      P.fourCount = outside.fourCount + isolated.fourCount ∧
      outside.fourCount ≤ data.incidence.bondComponentNumber source.outside ∧
      isolated.fourCount ≤ data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      C.Ycomp ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧
      (∀ a ∈ C.Ycomp, M.degreeIn T a = 4) ∧
      M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) ∧
      M.tb15YAttachment C T ∧
      M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) := by
  subst upper
  subst Y
  let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
    (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
  have yMiddle : Y ⊆ R.atomsThinIoo lower sel.zetaU :=
    proposition1213Y_subset R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
  have closed := q1213_actual_Y_component_closed R wf.linePathWellFormed.bondOrientation
    (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
  have forestY := q1213_actual_Y_isForest R wf.linePathWellFormed.bondOrientation
    (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
  have uniqueY := uniqueSource
  have attachedY : ∀ y (hy : y ∈ Y),
      (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfAtomIn Y ⟨y, hy⟩) (R.atomsAtThin sel.zetaU)).Nonempty := by
    intro y hy
    have loHi : ∀ z, some lower = some z → z.Lt sel.zetaU := by
      intro z equal
      cases Option.some.inj equal
      exact zetaOrdered
    have meets : ∀ p ∈ sel.lineSet,
        data.incidence.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU) p := by
      intro p selected
      exact (Finset.mem_filter.mp selected).2
    exact q1213_actual_Y_upper_attachment R wf.linePathWellFormed wf.linePathWellFormed.bondOrientation
      empty ordered (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet
      (some lower) sel.zetaU loHi meets ⟨y, hy⟩
  exact q1215_actual_free_component_canonical_prefix data wf regular noTwo full R empty
    lower sel.zetaU Y ordered zetaOrdered yMiddle closed forestUpper forestLower forestY uniqueY attachedY


end Prop1215OriginalSelectorFreePrefix

section Prop1215OriginalSelectorStrongCleanup

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

theorem q1215Thin_q1215_original_selector_free_strong_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1215ThinUpper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (upperEq : upper = sel.zetaU) (zetaOrdered : lower.Lt upper)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) upper)
    (uniqueSource : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation
      Y (R.atomsAtThin upper))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let S₀ := Finset.univ \ C.outside
    let boundary := C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun boundary S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun boundary (S \ C.isolated) closingCuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S₀ ∧
      sweep.start = S₀ ∧ sweep.remaining = S ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S₀ cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧ sweep.fourCount = 0 ∧
      isolated.start = S ∧ isolated.remaining = S \ C.isolated ∧
      closing.start = S \ C.isolated ∧ closing.remaining = T ∧
      closing.steps = M.proposition1218DegreeTwoSteps (S \ C.isolated) closingCuts ∧
      (∀ sa ∈ closing.steps, M.PieceIsTwo sa.1 sa.2) ∧ closing.fourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = T ∧
      P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps ∧
      P.fourCount = outside.fourCount + isolated.fourCount ∧
      outside.fourCount ≤ data.incidence.bondComponentNumber source.outside ∧
      isolated.fourCount ≤ data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      C.Ycomp ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧
      (∀ a ∈ C.Ycomp, M.degreeIn T a = 4) ∧
      M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) ∧
      M.tb15YAttachment C T ∧
      M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper)
      ∧ ∃ (cleanup Q : M.proposition1217Run), cleanup.start = T ∧
        ∃ inside : cleanup.remaining ⊆ T,
          C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
          (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining →
            M.portForm cleanup.remaining p = M.portForm T p) ∧
          (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
          Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧
          Q.steps = P.steps ++ cleanup.steps ∧ Q.fourCount = P.fourCount ∧
          Q.fourCount ≤ data.incidence.bondComponentNumber source.outside +
            data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
              (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
          (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
          C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
          (∀ a ∈ C.Ycomp, M.degreeIn Q.remaining a = 4) ∧
          let U := q1215_option1_terminal_partition C T
          let V := U.retain cleanup.remaining inside
          M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
            M.proposition1217IsCanonicalUD C.hbond V ∧
            M.proposition1217FullComponentNumber V ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
            (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
              2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
                (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                  ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
            M.proposition1217LowerComponentsCondition V := by
  intro source A free C M S₀ boundary
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨_nativeFull, _nativeEmpty, nativeOrdered, _whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R ordered lower upper
  have originalY := q1215_actual_free_original_Y_components data wf R empty ordered
    lower upper (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet
  rw [← sourceY] at originalY
  have nativeMiddle := originalY.1
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    first, last, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom, keepY, freeY, fourY,
    canonical, currentAttached, upperCount⟩ :=
    q1215Thin_q1215_original_selector_free_canonical_prefix data wf regular noTwo full R empty
      lower upper Y ordered sel upperEq zetaOrdered sourceY uniqueSource forestUpper forestLower
  obtain ⟨cleanup, cleanupStart, inside, keep, _noBottom, _lowerTerminal, strong, zero,
    cleanupShapes, forms, degrees, _origin⟩ :=
    q1215_actual_boundary_strong_cleanup wfFree.linePathWellFormed wfFree.parentAcyclic
      regularFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts noTwoFree
      C zetaOrdered nativeMiddle nativeOrdered T finalInside terminal canonical.2.2
  let U := q1215_option1_terminal_partition C T
  let V := U.retain cleanup.remaining inside
  have fullCount : M.proposition1217FullComponentNumber U ≤
      data.incidence.bondComponentNumber (R.atomsAtThin upper) :=
    (q1215_option1_full_upper_component_count_le wfFree.linePathWellFormed
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts C T currentAttached U rfl rfl).trans upperCount
  have vState : V.state = cleanup.remaining := rfl
  have vLower : V.lower = C.downSet T ∩ cleanup.remaining := rfl
  have vUpper : V.upper = C.upSet T := Finset.inter_eq_left.mpr keep
  have strongV : ∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
        (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn V.state n = 3 := by
    simpa only [vState, vLower, vUpper] using strong
  have keptY : C.Ycomp ⊆ cleanup.remaining := by
    intro a inY
    apply keep
    rw [opt1_upSet_eq]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨keepY inY, Finset.mem_union_right _ inY⟩)
  have newFull := p1218_survivor_full_upper_eq U cleanup.remaining inside keep forms
  have join : cleanup.start = P.remaining := cleanupStart.trans pEnd.symm
  let Q := P.appendRun cleanup join
  have qEnd : Q.remaining = cleanup.remaining := P.appendRun_remaining cleanup join
  have qCost : Q.fourCount = P.fourCount := by
    change (P.appendRun cleanup join).fourCount = _
    rw [proposition1217Run.appendRun_fourCount, zero, Nat.add_zero]
  refine ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    first, last, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom, keepY, freeY, fourY,
    canonical, currentAttached, upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, pStart, qEnd, rfl, qCost, ?_, ?_, ?_, ?_, ?_, fullCount,
    p1218_survivor_partition_canonical U canonical cleanup.remaining inside forms,
    newFull.le.trans fullCount, strongV, p1218_current_alternative_lower_components C.hbond V strongV⟩
  · rw [qCost, exactCost]
    exact Nat.add_le_add outsideBudget isolatedBudget
  · intro sa member
    change sa ∈ P.steps ++ cleanup.steps at member
    rcases List.mem_append.mp member with earlier | later
    · exact shapes sa earlier
    · rcases cleanupShapes sa later with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
  · simpa only [qEnd] using keptY
  · rw [qEnd]
    intro p member
    obtain ⟨alive, inY⟩ := Finset.mem_inter.mp member
    rw [forms p alive]
    exact freeY p (Finset.mem_inter.mpr ⟨inside alive, inY⟩)
  · rw [qEnd]
    intro a member
    exact (degrees a (keptY member)).trans (fourY a member)


end Prop1215OriginalSelectorStrongCleanup

section Prop1215OriginalSelectorCountedCleanup

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

theorem q1215Thin_q1215_original_selector_counted_strong_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1215ThinUpper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (upperEq : upper = sel.zetaU) (zetaOrdered : lower.Lt upper)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) upper)
    (uniqueSource : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation
      Y (R.atomsAtThin upper))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let S₀ := Finset.univ \ C.outside
    let boundary := C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun boundary S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun boundary (S \ C.isolated) closingCuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S₀ ∧
      sweep.start = S₀ ∧ sweep.remaining = S ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S₀ cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧ sweep.fourCount = 0 ∧
      isolated.start = S ∧ isolated.remaining = S \ C.isolated ∧
      closing.start = S \ C.isolated ∧ closing.remaining = T ∧
      closing.steps = M.proposition1218DegreeTwoSteps (S \ C.isolated) closingCuts ∧
      (∀ sa ∈ closing.steps, M.PieceIsTwo sa.1 sa.2) ∧ closing.fourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = T ∧
      P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps ∧
      P.fourCount = outside.fourCount + isolated.fourCount ∧
      outside.fourCount ≤ data.incidence.bondComponentNumber source.outside ∧
      isolated.fourCount ≤ data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      C.Ycomp ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧
      (∀ a ∈ C.Ycomp, M.degreeIn T a = 4) ∧
      M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) ∧
      M.tb15YAttachment C T ∧
      M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper)
      ∧ ∃ (cleanup Q : M.proposition1217Run), cleanup.start = T ∧
        ∃ inside : cleanup.remaining ⊆ T,
          C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
          (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining →
            M.portForm cleanup.remaining p = M.portForm T p) ∧
          (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
          Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧
          Q.steps = P.steps ++ cleanup.steps ∧ Q.fourCount = P.fourCount ∧
          Q.fourCount ≤ data.incidence.bondComponentNumber source.outside +
            data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
              (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
          (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
          C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
          (∀ a ∈ C.Ycomp, M.degreeIn Q.remaining a = 4) ∧
          let U := q1215_option1_terminal_partition C T
          let V := U.retain cleanup.remaining inside
          M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
            M.proposition1217IsCanonicalUD C.hbond V ∧
            M.proposition1217FullComponentNumber V ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
            (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
              2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
                (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                  ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
            M.proposition1217LowerComponentsCondition V
            ∧ data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y ≤
              (M.proposition1218StageTwoLowerComponents V.state V.lower).card
            ∧ data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y ≤
              M.bondComponentNumber V.lower := by
  intro source A free C M S₀ boundary
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    first, last, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom, keepY, freeY, fourY,
    canonical, currentAttached, upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, qStart, qEnd, qSteps, qCost, qBudget, qShapes, qY, qFreeY, qFourY,
    fullCount, newCanonical, newFull, strong, lowerCondition⟩ :=
    q1215Thin_q1215_original_selector_free_strong_cleanup data wf regular noTwo full R empty
      lower upper Y ordered sel upperEq zetaOrdered sourceY uniqueSource forestUpper forestLower
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨nativeFull, _nativeEmpty, nativeOrdered, whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R ordered lower upper
  have nativeY := q1215_actual_free_original_Y_components data wf R empty ordered
    lower upper (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet
  rw [← sourceY] at nativeY
  have yMiddle : Y ⊆ R.atomsThinIoo lower upper := by
    rw [sourceY]
    exact proposition1213Y_subset R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) upper
  have counts := q1215_actual_boundary_cleanup_component_counts wfFree.linePathWellFormed
    wfFree.parentAcyclic regularFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
    nativeFull C nativeOrdered zetaOrdered nativeY.1 nativeY.2 whole first last cleanup keep forms
  have exactG := q1215_actual_ordered_band_G_count data wf R empty lower upper Y ordered zetaOrdered yMiddle
  rw [exactG] at counts
  exact ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    first, last, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom, keepY, freeY, fourY,
    canonical, currentAttached, upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, qStart, qEnd, qSteps, qCost, qBudget, qShapes, qY, qFreeY, qFourY,
    fullCount, newCanonical, newFull, strong, lowerCondition, counts⟩


end Prop1215OriginalSelectorCountedCleanup

section Prop1215ActualBoundaryGoodBondSurvival

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

theorem q1215Thin_q1215_actual_boundary_good_bond_family_cleanup_survives
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : q1215ThinUpper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (lower : ThinLayer data.layers.bounds)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt sel.zetaU)
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU
    let A := R.atomsThinIcc lower sel.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.zetaU Y
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    let M := free.incidence
    ∀ (S T : Finset M.Atom) (cuts closingCuts : List M.Atom),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S →
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T →
      ∀ cleanup : M.proposition1217Run,
        C.upSet T ⊆ cleanup.remaining →
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) →
        ∃ original : {p : data.incidence.Line // p ∈ q1215CoreS3 sel lower} ↪ data.incidence.BondEdge,
        ∃ lift : {p : data.incidence.Line // p ∈ q1215CoreS3 sel lower} ↪ M.BondEdge,
          ∀ p,
            tc15AttachedTo data.incidence wf.linePathWellFormed.bondOrientation Y (original p) p.val ∧
            (ports (C.hbond.portOnSide (lift p) .bottom)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original p) .bottom ∧
            (ports (C.hbond.portOnSide (lift p) .top)).val = wf.linePathWellFormed.bondOrientation.portOnSide (original p) .top ∧
            (atoms (C.hbond.parentAtom (lift p))).val = wf.linePathWellFormed.bondOrientation.parentAtom (original p) ∧
            (atoms (C.hbond.childAtom (lift p))).val = wf.linePathWellFormed.bondOrientation.childAtom (original p) ∧
            C.hbond.parentAtom (lift p) ∈ C.upSet T ∧
            C.hbond.childAtom (lift p) ∈ C.downSet T ∩ cleanup.remaining ∧
            M.SegmentIntact cleanup.remaining (lift p).val := by
  intro Y A free C atoms ports M S T cuts closingCuts first last cleanup keep forms
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  obtain ⟨nativeFull, _nativeEmpty, nativeOrdered, whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R ordered lower sel.zetaU
  obtain ⟨nativeMiddle, nativeClosed⟩ := q1215_actual_free_original_Y_components data wf R empty ordered
    lower sel.zetaU (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet
  have yMiddle : Y ⊆ R.atomsThinIoo lower sel.zetaU := proposition1213Y_subset R
    wf.linePathWellFormed.bondOrientation (data.layers.linesCrossingAt sel.layerBelow)
    sel.lineSet (some lower) sel.zetaU
  obtain ⟨original, good⟩ := q1215Core_q1215_actual_S3_good_bond_embedding wf.linePathWellFormed empty
    ordered cap sel lower forestLower
  obtain ⟨lift, spec⟩ := q1215_actual_ordered_given_good_bond_family data wf R empty lower sel.zetaU Y ordered zetaOrdered yMiddle
    original (fun p => (good p).1) (fun p => (good p).2.2.2)
  refine ⟨original, lift, ?_⟩
  intro p
  obtain ⟨bottom, top, parent, child, parentTarget, c, childComp, counted⟩ := spec p
  obtain ⟨intact, parentUp, childDown⟩ := q1215_actual_boundary_counted_bond_cleanup_seed
    wfFree.linePathWellFormed wfFree.parentAcyclic regularFree wfFree.atomsHaveTwoTopPorts
    wfFree.atomsHaveTwoBottomPorts nativeFull C nativeOrdered zetaOrdered nativeMiddle nativeClosed
    whole first last cleanup keep forms
    (lift p) c parentTarget childComp counted
  exact ⟨(good p).2.2.1, bottom, top, parent, child, parentUp, childDown, intact⟩


end Prop1215ActualBoundaryGoodBondSurvival

section Prop1215ActualBoundaryGoodDensity

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

theorem q1215Thin_q1215_actual_boundary_cleanup_good_connection_density
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : q1215ThinChoice data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (constants : C1215Constants data.layers.bounds gamma K)
    (lower : ThinLayer data.layers.bounds) (chosen : sel.zetaD = some lower)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt sel.upper.zetaU)
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.upper.zetaU Y
    let M := free.incidence
    ∀ (S T : Finset M.Atom) (cuts closingCuts : List M.Atom),
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (Finset.univ \ C.outside) cuts S →
      M.Section15MaintrDegreeTwoRun
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD) (S \ C.isolated) closingCuts T →
      ∀ (cleanup : M.proposition1217Run) (inside : cleanup.remaining ⊆ T),
        C.upSet T ⊆ cleanup.remaining →
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) →
        let V := (q1215_option1_terminal_partition C T).retain cleanup.remaining inside
        (∀ H ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
          2 ≤ (M.udIntactBondsBetween C.hbond V.state H V.upper).card ∨
            (M.udIntactBondsBetween C.hbond V.state H V.upper).card = 1 ∧
              ∃ n ∈ H, M.degreeIn V.state n = 3) →
        ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
          (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
          ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  intro Y A free C M S T cuts closingCuts first last cleanup inside keep forms V alternative
  obtain ⟨_original, lift, spec⟩ := q1215Thin_q1215_actual_boundary_good_bond_family_cleanup_survives
    data wf regular full R empty gamma K cap sel.upper lower ordered zetaOrdered forestLower
    S T cuts closingCuts first last cleanup keep forms
  let edges : {p : data.incidence.Line // p ∈ q1215CoreS3 sel.upper lower} ↪ M.Edge :=
    lift.trans ⟨Subtype.val, Subtype.val_injective⟩
  let E := Finset.univ.map edges
  have card : E.card = (q1215CoreS3 sel.upper lower).card := by simp [E]
  have count := (q1215Core_q1215_actual_selected_lines_source wf.linePathWellFormed empty ordered
    cap sel constants lower chosen).1
  refine ⟨E, card, ?_, ?_⟩
  · rw [card]
    exact count
  · intro e member
    obtain ⟨p, _, equal⟩ := Finset.mem_map.mp member
    subst e
    obtain ⟨_attached, _bottom, _top, _parent, _child, parentUp, childDown, intact⟩ := spec p
    apply p1218_current_alternative_all_connections_good C.hbond V alternative
    refine ⟨intact, C.hbond.parentAtom (lift p), ?_, C.hbond.childAtom (lift p), childDown, ?_⟩
    · exact Finset.mem_inter.mpr ⟨parentUp, keep parentUp⟩
    · exact Or.inl (C.hbond.parentVia_endpoints (lift p))


end Prop1215ActualBoundaryGoodDensity

section Prop1215OriginalSelectionDenseCleanup

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

theorem q1215Thin_q1215_original_selection_dense_strong_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1215ThinChoice data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (constants : C1215Constants data.layers.bounds gamma K)
    (chosen : sel.zetaD = some lower) (upperEq : upper = sel.upper.zetaU)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) upper)
    (uniqueSource : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation
      Y (R.atomsAtThin upper))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let S₀ := Finset.univ \ C.outside
    let boundary := C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun boundary S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun boundary (S \ C.isolated) closingCuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S₀ ∧
      sweep.start = S₀ ∧ sweep.remaining = S ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S₀ cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧ sweep.fourCount = 0 ∧
      isolated.start = S ∧ isolated.remaining = S \ C.isolated ∧
      closing.start = S \ C.isolated ∧ closing.remaining = T ∧
      closing.steps = M.proposition1218DegreeTwoSteps (S \ C.isolated) closingCuts ∧
      (∀ sa ∈ closing.steps, M.PieceIsTwo sa.1 sa.2) ∧ closing.fourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = T ∧
      P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps ∧
      P.fourCount = outside.fourCount + isolated.fourCount ∧
      outside.fourCount ≤ data.incidence.bondComponentNumber source.outside ∧
      isolated.fourCount ≤ data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      C.Ycomp ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧
      (∀ a ∈ C.Ycomp, M.degreeIn T a = 4) ∧
      M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) ∧
      M.tb15YAttachment C T ∧
      M.bondComponentNumber (C.refinement.atomsAtThin C.zetaU) ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper)
      ∧ ∃ (cleanup Q : M.proposition1217Run), cleanup.start = T ∧
        ∃ inside : cleanup.remaining ⊆ T,
          C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
          (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining →
            M.portForm cleanup.remaining p = M.portForm T p) ∧
          (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
          Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧
          Q.steps = P.steps ++ cleanup.steps ∧ Q.fourCount = P.fourCount ∧
          Q.fourCount ≤ data.incidence.bondComponentNumber source.outside +
            data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
              (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
          (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
          C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
          (∀ a ∈ C.Ycomp, M.degreeIn Q.remaining a = 4) ∧
          let U := q1215_option1_terminal_partition C T
          let V := U.retain cleanup.remaining inside
          M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
            M.proposition1217IsCanonicalUD C.hbond V ∧
            M.proposition1217FullComponentNumber V ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
            (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
              2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
                (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                  ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
            M.proposition1217LowerComponentsCondition V
            ∧ data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y ≤
              (M.proposition1218StageTwoLowerComponents V.state V.lower).card
            ∧ data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y ≤
              M.bondComponentNumber V.lower
            ∧ ∃ E : Finset M.Edge, E.card = (q1215CoreS3 sel.upper lower).card ∧
              (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
              ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  subst upper
  subst Y
  intro source A free C M S₀ boundary
  let Y := proposition1213Y R wf.linePathWellFormed.bondOrientation
    (data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU
  have zetaOrdered : lower.Lt sel.upper.zetaU :=
    ThinLayer.lt_of_le_of_lt (sel.zetaD_le lower chosen) sel.upper.zetaZero_lt
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    first, last, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom, keepY, freeY, fourY,
    canonical, currentAttached, upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, qStart, qEnd, qSteps, qCost, qBudget, qShapes, qY, qFreeY, qFourY,
    fullCount, newCanonical, newFull, strong, lowerCondition, currentG, ambientG⟩ :=
    q1215Thin_q1215_original_selector_counted_strong_cleanup data wf regular noTwo full R empty
      lower sel.upper.zetaU Y ordered sel.upper rfl zetaOrdered rfl uniqueSource forestUpper forestLower
  have density := q1215Thin_q1215_actual_boundary_cleanup_good_connection_density data wf regular full
    R empty gamma K cap sel constants lower chosen ordered zetaOrdered forestLower
    S T cuts closingCuts first last cleanup inside keep forms strong
  exact ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    first, last, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom, keepY, freeY, fourY,
    canonical, currentAttached, upperCount, cleanup, Q, cleanupStart, inside, keep, zero,
    forms, degrees, qStart, qEnd, qSteps, qCost, qBudget, qShapes, qY, qFreeY, qFourY,
    fullCount, newCanonical, newFull, strong, lowerCondition, currentG, ambientG, density⟩


end Prop1215OriginalSelectionDenseCleanup

end Boltzmann.HardSphere
