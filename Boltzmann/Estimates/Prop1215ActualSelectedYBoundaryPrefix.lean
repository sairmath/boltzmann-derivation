module

public import Boltzmann.Estimates.Prop1215ActualBoundaryInnerPrefix
public import Boltzmann.Estimates.Prop1215ActualBoundaryYInvariant

/-!
# One actual four-block prefix retains the selected Y and is terminal everywhere

Call the actual boundary-only prefix producer once. Read the literal
Definition 12.13 Y on those same traces to prove its retention, no fixed
ports and degree four. Boundary terminality then becomes terminality on
all remaining atoms, while every original chronological block and source
Four budget is kept. No Opt1Geometry or segment-zone premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The actual inner prefix is constructed from actual thin order, with
exact chronology, terminal state, elementary shapes and source Four costs. -/
theorem q1215_actual_selected_Y_boundary_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (C : data.incidence.Opt1Setup)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    (crossingSet lineSet : Finset data.incidence.Line)
    (actualY : C.Ycomp = proposition1213Y C.refinement C.hbond crossingSet lineSet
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
      (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧ M.Opt1MonoInvariant C ⟨T, .finished⟩ := by
  intro M S₀ boundary
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, start, remaining, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, containment, terminal, finalTop, finalBottom⟩ :=
    q1215_actual_boundary_option1_inner_prefix data wf regular noTwo full C ordered zetaOrdered whole
  obtain ⟨mono, freeY, keepY, fourY⟩ := q1215_actual_boundary_inner_Y_invariants
    wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    full C ordered zetaOrdered whole crossingSet lineSet actualY firstTrace closingTrace
  refine ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, start, remaining, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, containment, terminal, finalTop, finalBottom, keepY, freeY, fourY, ?_, mono⟩
  intro a alive two
  have band := (Finset.mem_sdiff.mp (containment alive)).1
  rcases Finset.mem_union.mp band with atBoundary | inY
  · exact terminal a (Finset.mem_inter.mpr ⟨atBoundary, alive⟩) two
  · have four := fourY a inY
    have impossible : (4 : ℕ) = 2 := four.symm.trans two
    exact (by decide : (4 : ℕ) ≠ 2) impossible

end Boltzmann.HardSphere
