module

public import Boltzmann.Molecule.Cutting.Prop1215ActualBandSetup
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeIsolatedFamily
public import Boltzmann.Molecule.Cutting.Prop1215ActualInnerPrefix

/-!
# Actual native inner prefix with costs paid by the original thin source

Construct the actual free closed band and its native setup from the
original source once. Run all four inner blocks on that same band, with
both native geometry and native Four charges discharged by literal source
readers. The returned native prefix retains the exact chronological list;
its outside and isolated costs are bounded by the original N regions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The original thin source produces the actual band's entire inner
prefix, charging both nonzero blocks to original source region counts. -/
theorem q1215_actual_thin_band_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let S₀ := Finset.univ \ C.outside
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun S₀ S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T ∧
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
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) := by
  intro source A free C M S₀
  let wfFree := generalCutOutputData_wellFormed data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨nativeGeometry, nativeFull, whole⟩ :=
    q1215_actual_free_band_setup_source data wf full R empty lower upper Y geometry
  obtain ⟨_up, _down, outsideReader, _isolated, _y, middleReader⟩ :=
    q1215_actual_free_band_setup_readers data wf R empty lower upper Y geometry
  have convex := q1215_actual_thin_band_parent_convex data.incidence R empty geometry.parentThin lower upper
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
    R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_refl _) (ThinLayer.le_of_lt geometry.zeta_lt)
  have targetInside : R.atomsAtThin upper ∪ R.atomsThinIoo lower upper ⊆ A := by
    intro a member
    rcases Finset.mem_union.mp member with inUpper | inMiddle
    · exact R.atomsAtThin_subset_atomsThinIcc (ThinLayer.le_of_lt geometry.zeta_lt)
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
    shapes, finalInside, terminal, finalTop, finalBottom⟩ :=
    q1215_actual_option1_inner_prefix free wfFree regularFree noTwoFree nativeFull C nativeGeometry whole
  exact ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget.trans outsideCount,
    isolatedBudget.trans isolatedCount, shapes, finalInside, terminal, finalTop, finalBottom⟩

end Boltzmann.Molecule.RawIncidence
