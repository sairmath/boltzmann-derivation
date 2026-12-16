module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinTraceGeometry
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinInnerPrefix
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceComponentCounts
public import Boltzmann.Molecule.Cutting.Prop1218SurvivorOriginalReduction

/-!
# Original thin N generates the canonical actual cleanup and its source bounds

Choose the actual four-block inner prefix and its counted strong cleanup
once. Original thin-N geometry, forests and Y attachments derive canonicality
and the original-upper full-component bound before and after this same
cleanup. Preserve the exact append, original outside/isolated Four budget,
strong current lower alternative, original native-band G bound and all Y.
This supplies actual source structure without assuming terminal Reduction 2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original thin source constructs one actual inner prefix/cleanup
and derives canonicality, full-upper budget and lower structure on its remainder. -/
theorem q1215_actual_thin_band_canonical_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (forestY : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation Y)
    (uniqueY : data.incidence.ForestUnionUniqueAttachment wf.linePathWellFormed.bondOrientation Y (R.atomsAtThin upper))
    (attachedY : ∀ y (hy : y ∈ Y),
      (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
        (data.incidence.componentOfAtomIn Y ⟨y, hy⟩) (R.atomsAtThin upper)).Nonempty) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom) (P cleanup Q : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S ∧
      M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ cleanup.start = T ∧
      ∃ inside : cleanup.remaining ⊆ T,
        C.upSet T ⊆ cleanup.remaining ∧ cleanup.fourCount = 0 ∧
        (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) ∧
        (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
        Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧ Q.steps = P.steps ++ cleanup.steps ∧
        Q.fourCount = P.fourCount ∧
        Q.fourCount ≤ data.incidence.bondComponentNumber source.outside +
          data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
            (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ data.incidence.bondComponentNumber (R.atomsAtThin upper) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤ M.bondComponentNumber V.lower := by
  intro source A free C M
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨nativeGeometry, nativeFull, whole⟩ :=
    q1215_actual_free_band_setup_source data wf full R empty lower upper Y geometry
  obtain ⟨cuts, closingCuts, S, T, _outside, _sweep, _isolated, _closing, P,
    first, last, _outsideStart, _outsideEnd, _sweepStart, _sweepEnd, _sweepSteps,
    _sweepTwo, _sweepZero, _isolatedStart, _isolatedEnd, _closingStart, _closingEnd, _closingSteps,
    _closingTwo, _closingZero, pStart, pEnd, _steps, exactCost, outsideBudget, isolatedBudget,
    shapes, _finalInside, terminal, _finalTop, _finalBottom⟩ :=
    q1215_actual_thin_band_inner_prefix data wf regular noTwo full R empty lower upper Y geometry
  obtain ⟨cleanup, ⟨cleanupStart, inside, keep, _noBottom, _lowerTerminal, strong, zero,
    cleanupShapes, forms, degrees, _origin, keepY, freeY⟩, _currentG, ambientG⟩ :=
    q1215_inner_traces_currentStrongCleanup_counted wfFree.linePathWellFormed wfFree.parentAcyclic regularFree
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts noTwoFree nativeFull nativeGeometry
      whole first last terminal
  let U := q1215_option1_terminal_partition C T
  let V := U.retain cleanup.remaining inside
  obtain ⟨canonical, fullCount⟩ := q1215_actual_thin_band_trace_geometry data wf regular full R empty lower upper Y
    geometry forestUpper forestLower forestY uniqueY attachedY S T cuts closingCuts first last terminal
  have vState : V.state = cleanup.remaining := rfl
  have vLower : V.lower = C.downSet T ∩ cleanup.remaining := rfl
  have upperEq : V.upper = C.upSet T := Finset.inter_eq_left.mpr keep
  have strongV : ∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
        (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn V.state n = 3 := by
    simpa only [vState, vLower, upperEq] using strong
  have newFull := p1218_survivor_full_upper_eq U cleanup.remaining inside keep forms
  have middle : cleanup.start = P.remaining := cleanupStart.trans pEnd.symm
  let Q := P.appendRun cleanup middle
  have qEnd : Q.remaining = cleanup.remaining := P.appendRun_remaining cleanup middle
  have qCost : Q.fourCount = P.fourCount := by
    change (P.appendRun cleanup middle).fourCount = _
    rw [proposition1217Run.appendRun_fourCount, zero, Nat.add_zero]
  refine ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, pStart, qEnd, rfl, qCost, ?_, ?_, ?_, ?_,
    canonical, fullCount, p1218_survivor_partition_canonical U canonical cleanup.remaining inside forms,
    ?_, strongV, p1218_current_alternative_lower_components C.hbond V strongV, ambientG⟩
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
  · simpa only [qEnd] using keepY
  · simpa only [qEnd] using freeY
  · exact newFull.le.trans fullCount

end Boltzmann.Molecule.RawIncidence
