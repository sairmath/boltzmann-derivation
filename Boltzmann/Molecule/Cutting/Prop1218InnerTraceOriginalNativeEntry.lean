module

public import Boltzmann.Molecule.Cutting.Prop1218SurvivorNativeReduction
public import Boltzmann.Molecule.Cutting.Prop1218SurvivorOriginalReduction
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceComponentCounts
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedComponentCount

/-!
# Actual inner traces supply the same original and materialized UD sources

Generate the counted strong cleanup on the terminal state of the exact
inner traces once. Its generated strong alternative, retained upper set,
port forms and original G count construct both survivor Reduction 2 and
literal fixed-materialization Reduction 2. The original source Reduction 2
is retained as an upstream input. No legacy bulk reachability or native
Reduction 2/count certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Select the actual counted cleanup once and construct all native entry
conditions on that same survivor, preserving the original G and budgets. -/
theorem p1218_inner_traces_original_native_entry
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (full : data.incidence.IsFull)
    {C : data.incidence.Opt1Setup} (geometry : data.incidence.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset data.incidence.Atom} {cuts closingCuts : List data.incidence.Atom}
    (first : data.incidence.Section15MaintrDegreeTwoRun
      (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : data.incidence.Section15MaintrDegreeTwoRun
      (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (terminal : ∀ a ∈ T, data.incidence.degreeIn T a ≠ 2)
    (U : data.incidence.proposition1217UD)
    (state : U.state = T) (upper : U.upper = C.upSet T)
    (lower : U.lower = C.downSet T)
    {rho cFive : ℝ} (reduction : data.incidence.proposition1217ReductionTwo C.hbond U rho cFive) :
    ∃ R : data.incidence.proposition1217Run,
      R.start = U.state ∧ ∃ inside : R.remaining ⊆ U.state,
        U.upper ⊆ R.remaining ∧
        (∀ p : data.incidence.Port, data.incidence.portAtom p ∈ R.remaining →
          data.incidence.portForm R.remaining p = data.incidence.portForm U.state p) ∧
        R.fourCount = 0 ∧
        (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
          data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        let V := U.retain R.remaining inside
        data.incidence.proposition1217ReductionTwo C.hbond V rho cFive ∧
        data.incidence.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
          data.incidence.bondComponentNumber V.lower ∧
        let F := generalCutOutputData data wf R.remainingᶜ false
        let native := (generalCutOutputData_wellFormed data wf R.remainingᶜ false).linePathWellFormed.bondOrientation
        let W := p1218_actual_fixed_partition data wf V
        F.incidence.proposition1217ReductionTwo native W rho cFive ∧
          data.incidence.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
            F.incidence.bondComponentNumber W.lower := by
  let M := data.incidence
  obtain ⟨R, ⟨start, subset, keep, _noBottom, _terminal, strong, four,
    shapes, forms, _degrees, _origin, _keepY, _freeY⟩, _currentG, ambientG⟩ :=
    q1215_inner_traces_currentStrongCleanup_counted wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo full geometry whole first last terminal
  have inside : R.remaining ⊆ U.state := by simpa only [state] using subset
  have kept : U.upper ⊆ R.remaining := by simpa only [upper] using keep
  have exactForms : ∀ p : M.Port, M.portAtom p ∈ R.remaining →
      M.portForm R.remaining p = M.portForm U.state p := by
    simpa only [state] using forms
  let V := U.retain R.remaining inside
  have vState : V.state = R.remaining := rfl
  have vUpper : V.upper = C.upSet T := by
    change U.upper ∩ R.remaining = _
    rw [Finset.inter_eq_left.mpr kept, upper]
  have vLower : V.lower = C.downSet T ∩ R.remaining := by
    change U.lower ∩ R.remaining = _
    rw [lower]
  have alternative : ∀ K ∈ M.proposition1218StageTwoLowerComponents V.state V.lower,
      2 ≤ (M.udIntactBondsBetween C.hbond V.state K V.upper).card ∨
        (M.udIntactBondsBetween C.hbond V.state K V.upper).card = 1 ∧
          ∃ n ∈ K, M.degreeIn V.state n = 3 := by
    simpa only [vUpper, vLower, vState] using strong
  have oldCount : M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
      M.bondComponentNumber V.lower := by
    simpa only [vLower] using ambientG
  refine ⟨R, start.trans state.symm, inside, kept, exactForms, four, shapes,
    p1218_survivor_original_reductionTwo C.hbond U reduction
      R.remaining inside kept exactForms alternative, oldCount,
    p1218_survivor_native_reductionTwo data wf regular C.hbond U reduction
      R.remaining inside kept exactForms alternative, ?_⟩
  exact oldCount.trans (p1218_actual_fixed_lower_component_count_le data wf regular C.hbond V)

end Boltzmann.Molecule.RawIncidence
