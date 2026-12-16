module

public import Boltzmann.Estimates.Prop1215OriginalSelectorCountedCleanup
public import Boltzmann.Estimates.Prop1215ActualBoundaryGoodDensity

/-!
# Original selection generates one dense canonical strong cleanup

Choose the actual four-block prefix and its zero-Four cleanup exactly once.
Keep every previous chronological block, literal original Y, original costs,
canonicality, full-upper budget and both original G lower bounds. The same
original S3 family gives an actual good UD edge family of exactly its size
and the printed eight-tenths rhoThird bound on this very survivor. Derive
strict boundary order from the original lower selection. No Opt1Geometry,
replacement source or terminal Reduction 2 premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- One original Definition 12.12 selection produces the full actual
canonical strong cleanup with its dense original-S3 good connection family. -/
theorem q1215_original_selection_dense_strong_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212 data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (cap : ∀ a, R.index a ≤ gamma + 1) (constants : C1215Constants data.layers.bounds gamma K)
    (chosen : sel.zetaD = some lower) (upperEq : upper = sel.upper.zetaU)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) upper)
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
            ∧ ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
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
    q1215_original_selector_counted_strong_cleanup data wf regular noTwo full R empty
      lower sel.upper.zetaU Y ordered sel.upper rfl zetaOrdered rfl forestUpper forestLower
  have density := q1215_actual_boundary_cleanup_good_connection_density data wf regular full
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

end Boltzmann.HardSphere
