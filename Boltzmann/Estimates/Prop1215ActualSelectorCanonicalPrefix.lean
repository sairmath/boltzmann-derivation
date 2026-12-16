module

public import Boltzmann.Estimates.Prop1215ActualSelectedYBoundaryPrefix
public import Boltzmann.Estimates.Prop1215ActualPartitionForests
public import Boltzmann.Molecule.Cutting.Prop1213YUniqueAttachment

/-!
# An actual selector produces a canonical boundary-prefix terminal

Call the same four-block prefix once. Definition 12.13 gives the Y forest;
the original Definition 12.12 upper selector and physical lifespan readers
give its unique upper attachment. The two original boundary forests then
produce a canonical literal terminal partition, preserving every trace,
chronological block, original source cost and Y invariant of the prefix.
No Opt1Geometry, assumed Y forest, or assumed Y attachment is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The actual inner prefix is constructed from actual thin order, with
exact chronology, terminal state, elementary shapes and source Four costs. -/
theorem q1215_actual_selector_boundary_canonical_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (C : data.incidence.Opt1Setup)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : Definition1212Upper C.layers C.hbond C.refinement gamma K)
    (upper : C.zetaU = sel.zetaU) (span : C.layers.AtomsWithinLifespans)
    (forestUpper : data.incidence.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaU))
    (forestLower : data.incidence.IsForestIn C.hbond (C.refinement.atomsAtThin C.zetaD))
    (actualY : C.Ycomp = proposition1213Y C.refinement C.hbond (C.layers.linesCrossingAt sel.layerBelow) sel.lineSet
      (some C.zetaD) C.zetaU) :
    let M := data.incidence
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
      outside.fourCount ≤ M.bondComponentNumber C.outside ∧
      isolated.fourCount ≤ M.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ boundary ∩ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaU) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) ∧
      C.Ycomp ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ C.Ycomp) ∧
      (∀ a ∈ C.Ycomp, M.degreeIn T a = 4) ∧
      (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧ M.Opt1MonoInvariant C ⟨T, .finished⟩ ∧
      M.proposition1217IsCanonicalUD C.hbond (q1215_option1_terminal_partition C T) := by
  intro M S₀ boundary
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, start, remaining, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, containment, terminal, finalTop, finalBottom, keepY, freeY, fourY, terminalAll, mono⟩ :=
    q1215_actual_selected_Y_boundary_inner_prefix data wf regular noTwo full C ordered zetaOrdered whole
      (C.layers.linesCrossingAt sel.layerBelow) sel.lineSet actualY
  have inMiddle : C.Ycomp ⊆ C.refinement.atomsThinIoo C.zetaD C.zetaU := by
    rw [actualY]
    exact proposition1213Y_subset C.refinement C.hbond (C.layers.linesCrossingAt sel.layerBelow)
      sel.lineSet (some C.zetaD) C.zetaU
  have forestY : M.IsForestIn C.hbond C.Ycomp := by
    rw [actualY]
    exact q1213_actual_Y_isForest C.refinement C.hbond (C.layers.linesCrossingAt sel.layerBelow)
      sel.lineSet (some C.zetaD) C.zetaU
  have attachedY := q1213_actual_Y_unique_upper_attachment wf.linePathWellFormed span ordered sel (some C.zetaD)
  rw [← upper, ← actualY] at attachedY
  have canonical := q1215_actual_partition_canonical wf.linePathWellFormed wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts C zetaOrdered inMiddle ordered T
    (containment.trans Finset.sdiff_subset) terminalAll mono.noTop finalBottom
    forestUpper forestLower forestY attachedY
  exact ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, start, remaining, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, containment, terminal, finalTop, finalBottom, keepY, freeY, fourY, terminalAll, mono, canonical⟩

end Boltzmann.HardSphere
