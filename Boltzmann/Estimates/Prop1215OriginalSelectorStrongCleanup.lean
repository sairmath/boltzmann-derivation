module

public import Boltzmann.Estimates.Prop1215OriginalSelectorFreePrefix
public import Boltzmann.Estimates.Prop1215ActualBoundaryStrongCleanup
public import Boltzmann.Molecule.Cutting.Prop1215ActualFullUpperBound
public import Boltzmann.Molecule.Cutting.Prop1218SurvivorOriginalReduction

/-!
# Original selector, actual boundary prefix and the same strong cleanup

Construct the original-selector prefix once and append its actual zero-Four
cleanup. Keep every chronological block and original source cost, the literal
original Y preimage, canonicality before and after cleanup, the original upper
full-component budget, and the strong lower-component condition. No
Opt1Geometry or final Reduction 2 or numerical conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The same original selector produces one canonical prefix and strong
cleanup, with unchanged Four cost and original component budgets. -/
theorem q1215_original_selector_free_strong_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (upperEq : upper = sel.zetaU) (zetaOrdered : lower.Lt upper)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) upper)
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
    q1215_original_selector_free_canonical_prefix data wf regular noTwo full R empty
      lower upper Y ordered sel upperEq zetaOrdered sourceY forestUpper forestLower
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

end Boltzmann.HardSphere
