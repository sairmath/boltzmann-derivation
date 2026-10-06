module

public import Boltzmann.Estimates.Prop1215ActualComponentBoundaryPrefix
public import Boltzmann.Estimates.Prop1215ActualFreeYComponents
public import Boltzmann.Estimates.Prop1215ActualBandOriginalForests
public import Boltzmann.Estimates.Prop1215ActualPartitionForests
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinInnerPrefix
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceYAttachment

/-!
# The original component selection produces the actual free-band canonical prefix

Use the existing actual free output and unchanged original-Y preimage.
Construct ONE four-block boundary prefix there, transport original source
forests and attachments, and derive the same terminal canonical partition,
current Y attachment, Y retention/freedom/degree four and exact chronology.
Both Four costs are paid by the original pre-band-cut source regions.
No Opt1Geometry, output Y reselection or terminal geometry is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original thin source produces the actual band's entire inner
prefix, charging both nonzero blocks to original source region counts. -/
theorem q1215_actual_free_component_canonical_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zetaOrdered : lower.Lt upper) (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    (closed : ∀ a ∈ Y, ∀ b ∈ R.atomsThinIoo lower upper,
      data.incidence.BondAdjacent a b → b ∈ Y)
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
  intro source A free C M S₀ boundary
  let wfFree := generalCutOutputData_wellFormed data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨nativeFull, _nativeEmpty, nativeOrdered, whole⟩ :=
    q1215_actual_free_band_thin_source data wf full R ordered lower upper
  obtain ⟨nativeMiddle, nativeClosed⟩ :=
    q1215_actual_free_middle_components data wf R empty ordered lower upper Y yMiddle closed
  obtain ⟨nativeForestUpper, nativeForestLower, nativeForestY, nativeUniqueY, nativeAttachedY, upperCount⟩ :=
    q1215_actual_band_original_forests data wf R empty lower upper Y ordered zetaOrdered yMiddle
      forestUpper forestLower forestY uniqueY attachedY
  have yReader (a : M.Atom) : a ∈ C.Ycomp ↔ (atoms a).val ∈ Y :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have middleReader (a : M.Atom) : a ∈ C.refinement.atomsThinIoo lower upper ↔
      (atoms a).val ∈ R.atomsThinIoo lower upper := by
    simp only [LayerData.Refinement.mem_atomsThinIoo]
    change (a ∉ (∅ : Finset M.Atom) ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
      (R.thinLayer (atoms a).val).Lt upper) ↔
      ((atoms a).val ∉ R.deleted ∧ lower.Lt (R.thinLayer (atoms a).val) ∧
        (R.thinLayer (atoms a).val).Lt upper)
    rw [empty]
    simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  have outsideReader (a : M.Atom) : a ∈ C.outside ↔ (atoms a).val ∈ source.outside := by
    simp only [Opt1Setup.outside, Finset.mem_sdiff]
    change (a ∈ C.refinement.atomsThinIoo lower upper ∧ a ∉ C.Ycomp) ↔
      ((atoms a).val ∈ R.atomsThinIoo lower upper ∧ (atoms a).val ∉ Y)
    exact and_congr (middleReader a) (not_congr (yReader a))
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty ordered lower upper
  have middleInside : R.atomsThinIoo lower upper ⊆ A := by
    intro a member
    have strict := (R.mem_atomsThinIoo lower upper a).mp member
    exact (R.mem_atomsThinIcc lower upper a).mpr
      ⟨strict.1, ThinLayer.le_of_lt strict.2.1, ThinLayer.le_of_lt strict.2.2⟩
  have outsideInside : source.outside ⊆ A := Finset.sdiff_subset.trans middleInside
  have outsideEq : C.outside = Finset.univ.filter (fun a => (atoms a).val ∈ source.outside) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact outsideReader a
  have outsideCount : M.bondComponentNumber C.outside ≤ data.incidence.bondComponentNumber source.outside := by
    rw [outsideEq]
    exact q1215_actual_free_region_component_count_le data wf A source.outside outsideInside
  have lowerInside : R.atomsAtThin lower ⊆ A :=
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt zetaOrdered)
  have targetInside : R.atomsAtThin upper ∪ R.atomsThinIoo lower upper ⊆ A := by
    intro a member
    rcases Finset.mem_union.mp member with inUpper | inMiddle
    · exact R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt zetaOrdered)
        (ThinLayer.le_refl _) inUpper
    · exact middleInside inMiddle
  have lowerEq : C.refinement.atomsAtThin lower =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin lower) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact q1215_actual_output_thin_fiber data wf A true R empty lower a
  have targetEq : C.refinement.atomsAtThin upper ∪ C.refinement.atomsThinIoo lower upper =
      Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr (q1215_actual_output_thin_fiber data wf A true R empty upper a) (middleReader a)
  have isolatedCount : M.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin lower)
      (C.refinement.atomsAtThin upper ∪ C.refinement.atomsThinIoo lower upper) ≤
      data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    rw [lowerEq, targetEq]
    exact q1215_actual_free_convex_isolated_family_le data wf A (R.atomsAtThin lower)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) lowerInside targetInside convex
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, _boundaryTerminal, _finalTop, finalBottom, keepY, freeY, fourY, terminal, mono⟩ :=
    q1215_component_boundary_inner_prefix free wfFree regularFree noTwoFree nativeFull C nativeOrdered
      zetaOrdered whole nativeMiddle nativeClosed
  have canonical := q1215_actual_partition_canonical wfFree.linePathWellFormed wfFree.atomsHaveTwoTopPorts
    wfFree.atomsHaveTwoBottomPorts C zetaOrdered nativeMiddle nativeOrdered T
    (finalInside.trans Finset.sdiff_subset) terminal mono.noTop finalBottom
    nativeForestUpper nativeForestLower nativeForestY nativeUniqueY
  have currentAttached := q1215_y_attachment_of_retained_full wfFree.linePathWellFormed
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts C T keepY fourY nativeAttachedY
  exact ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget.trans outsideCount,
    isolatedBudget.trans isolatedCount, shapes, finalInside, terminal, mono.noTop, finalBottom,
    keepY, freeY, fourY, canonical, currentAttached, upperCount⟩

end Boltzmann.HardSphere
