module

public import Boltzmann.Estimates.Prop1215ActualFreeComponentCanonicalPrefix
public import Boltzmann.Molecule.Cutting.Prop1213YUpperAttachment
public import Boltzmann.Molecule.Cutting.Prop1213YUniqueAttachment

/-!
# Original selector produces the canonical actual free-band prefix

The original Definition 12.12 upper selector and literal Definition 12.13
Y derive its middle containment, component closure, forest and both upper
attachment clauses. Feed those source properties into ONE actual free-band
prefix with the unchanged original-Y preimage. Retain every exact original
cost, chronological block, Y invariant and terminal canonical/attachment
conclusion, with no Opt1Geometry or output Y reselection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original thin source produces the actual band's entire inner
prefix, charging both nonzero blocks to original source region counts. -/
theorem q1215_original_selector_free_canonical_prefix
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
  have uniqueY := q1213_actual_Y_unique_upper_attachment wf.linePathWellFormed
    wf.atomsWithinLifespans ordered sel (some lower)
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

end Boltzmann.HardSphere
