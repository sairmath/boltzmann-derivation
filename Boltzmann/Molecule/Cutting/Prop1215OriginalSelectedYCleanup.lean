module

public import Boltzmann.Molecule.Cutting.Prop1215ActualSelectedYCleanup
public import Boltzmann.Molecule.Cutting.Prop1213YUpperAttachment
public import Boltzmann.Molecule.Cutting.Prop1213YUniqueAttachment

/-!
# The original selected Y supplies its own upper attachments

Use the original Definition 12.12 upper selection and its actual Definition
12.13 Y. The original selected lines supply attachment existence, while
physical crossing geometry and original line order supply uniqueness.
The same actual band prefix and cleanup retain every original-N count.
Neither forestY nor either upper attachment clause is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem source_attachments
    {M : RawIncidence} {layers : LayerData M} (R : layers.Refinement)
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    (span : layers.AtomsWithinLifespans) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper layers hbond R gamma K)
    (lower : ThinLayer layers.bounds) (loHi : lower.Lt sel.zetaU)
    (Y : Finset M.Atom)
    (sourceY : Y = proposition1213Y R hbond (layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU) :
    M.ForestUnionUniqueAttachment hbond Y (R.atomsAtThin sel.zetaU) ∧
      ∀ y (hy : y ∈ Y), (M.udBondsBetween hbond (M.componentOfAtomIn Y ⟨y, hy⟩) (R.atomsAtThin sel.zetaU)).Nonempty := by
  subst Y
  constructor
  · exact q1213_actual_Y_unique_upper_attachment path span ordered sel (some lower)
  · intro y hy
    have loHi' : ∀ z, some lower = some z → z.Lt sel.zetaU := by
      intro z eq
      cases Option.some.inj eq
      exact loHi
    have meets : ∀ p ∈ sel.lineSet, M.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU) p := by
      intro p selected
      exact (Finset.mem_filter.mp selected).2
    exact q1213_actual_Y_upper_attachment R path hbond empty ordered (layers.linesCrossingAt sel.layerBelow)
      sel.lineSet (some lower) sel.zetaU loHi' meets ⟨y, hy⟩

/-- The actual original selected Y supplies forest and both attachment
clauses for the same canonical cleanup with original-N counts. -/
theorem q1215_original_selected_Y_canonical_cleanup
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (gamma : ℕ) (K : LayerSelectionConstants)
    (sel : Definition1212Upper data.layers wf.linePathWellFormed.bondOrientation R gamma K)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower sel.zetaU Y))
    (forestUpper : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin sel.zetaU))
    (forestLower : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower))
    (sourceY : Y = proposition1213Y R wf.linePathWellFormed.bondOrientation
      (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet (some lower) sel.zetaU) :
    let source := q1215_source_thin_setup data wf R lower sel.zetaU Y
    let A := R.atomsThinIcc lower sel.zetaU
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower sel.zetaU Y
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
            (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) ∧
        let U := q1215_option1_terminal_partition C T
        let V := U.retain cleanup.remaining inside
        M.proposition1217IsCanonicalUD C.hbond U ∧
          M.proposition1217FullComponentNumber U ≤ data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
          M.proposition1217IsCanonicalUD C.hbond V ∧
          M.proposition1217FullComponentNumber V ≤ data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
          (∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
            2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
              (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
                ∃ n ∈ K, M.degreeIn V.state n = 3) ∧
          M.proposition1217LowerComponentsCondition V ∧
          data.incidence.definition1214LayerG wf.linePathWellFormed.bondOrientation R lower sel.zetaU Y ≤ M.bondComponentNumber V.lower := by
  obtain ⟨uniqueY, attachedY⟩ := source_attachments R wf.linePathWellFormed wf.linePathWellFormed.bondOrientation
    wf.atomsWithinLifespans empty geometry.parentThin sel lower geometry.zeta_lt Y sourceY
  exact q1215_actual_selected_Y_canonical_cleanup data wf regular noTwo full R empty lower sel.zetaU Y
    geometry forestUpper forestLower (data.layers.linesCrossingAt sel.layerBelow) sel.lineSet sourceY uniqueY attachedY

end Boltzmann.Molecule.RawIncidence
