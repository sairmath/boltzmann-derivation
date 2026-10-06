module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinOriginalGCleanup
public import Boltzmann.Molecule.Cutting.Prop1213YForest

/-!
# The actual Proposition 12.13 Y enters the same canonical cleanup

Instantiate Y by the original Definition 12.13 component union. Its forest
property is proved from that definition. Retain the same original thin-N
source, actual free band, generated prefix/cleanup, canonicality, all
original component budgets and original G. No Y-forest certificate is an
input; its original geometry and attachment clauses remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual Definition 12.13 Y supplies its own forest condition for
the same actual thin-N canonical cleanup and all original source counts. -/
theorem q1215_actual_selected_Y_canonical_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin upper))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (crossingSet lineSet : Finset data.incidence.Line)
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation crossingSet lineSet (some lower) upper)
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
          data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower upper Y ≤ M.bondComponentNumber V.lower := by
  have forestY : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation Y := by
    rw [sourceY]
    exact q1213_actual_Y_isForest R wf.linePathWellFormed.bondOrientation crossingSet lineSet (some lower) upper
  exact q1215_actual_thin_band_original_G_cleanup data wf regular noTwo full R empty lower upper Y
    geometry forestUpper forestLower forestY uniqueY attachedY

end Boltzmann.Molecule.RawIncidence
