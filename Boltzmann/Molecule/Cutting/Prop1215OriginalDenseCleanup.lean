module

public import Boltzmann.Molecule.Cutting.Prop1215OriginalSelectedYCleanup
public import Boltzmann.Molecule.Cutting.Prop1215ActualGoodConnectionDensity

/-!
# Original selection generates one canonical cleanup with good UD density

Generate the original-selected-Y inner prefix and cleanup once. Supply
its actual traces, retention, port forms and strong component alternative
to the good-family density theorem. Every previous original-N cost and
component bound remains attached to this same chronological run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Original selection constructs one canonical cleanup with original-N
costs and component bounds and a concrete dense family of good UD edges. -/
theorem q1215_original_selected_dense_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (gamma : ℕ) (K : LayerSelectionConstants) (cap : ∀ a, R.index a ≤ gamma + 1)
    (sel : Definition1212 data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (constants : C1215Constants data.layers.bounds gamma K) (chosen : sel.zetaD = some lower)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower sel.upper.zetaU Y))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin sel.upper.zetaU))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.upper.layerBelow) sel.upper.lineSet (some lower) sel.upper.zetaU) :
    let source := q1215_source_thin_setup data wf R lower sel.upper.zetaU Y
    let A := R.atomsThinIcc lower sel.upper.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.upper.zetaU Y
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
            (R.atomsAtThin sel.upper.zetaU ∪ R.atomsThinIoo lower sel.upper.zetaU) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ data.incidence.bondComponentNumber (R.atomsAtThin sel.upper.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower sel.upper.zetaU Y ≤ M.bondComponentNumber V.lower ∧
          ∃ E : Finset M.Edge, E.card = (c1215S3 sel.upper lower).card ∧
            (8 / 10 : ℝ) * (sel.rhoThird : ℝ) ≤ (E.card : ℝ) ∧
            ∀ e ∈ E, M.proposition1217IsGoodUDConnection V e := by
  subst Y
  intro source A free C M
  obtain ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition, originalG⟩ :=
    q1215_original_selected_Y_canonical_cleanup data wf regular noTwo full R empty lower _ gamma K sel.upper
      geometry forestUpper forestLower rfl
  have density := q1215_actual_cleanup_good_connection_density data wf regular full R empty gamma K cap
    sel constants lower chosen forestLower geometry S T cuts closingCuts first last cleanup inside keep forms strong
  exact ⟨cuts, closingCuts, S, T, P, cleanup, Q, first, last, pStart, pEnd, cleanupStart,
    inside, keep, zero, forms, degrees, qStart, qEnd, steps, exactCost, budget, shapes,
    keepY, freeY, canonical, fullCount, newCanonical, newFullCount, strong, lowerCondition, originalG, density⟩

end Boltzmann.Molecule.RawIncidence
