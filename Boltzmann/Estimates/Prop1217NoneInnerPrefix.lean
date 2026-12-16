module

public import Boltzmann.Estimates.Prop1217NoneUpperSegmentSweep
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeUpRun

/-!
# The genuine none Option 1 inner prefix

Execute the unselected strict-lower components by actual free UP and then
the upper-only degree-two sweep. The same chronological concatenation
retains the original Y, all its free ports and degree four. Its remaining
carrier is a forest without degree-two atoms, with a derived global
no-top guard. The only Four cost is the actual outside component budget.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Source component closure and forest geometry produce the actual none
inner prefix, rather than postulating its terminal state or final counts. -/
theorem q1217_none_component_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (upper : ThinLayer data.layers.bounds) (allBelow : ∀ a, (R.thinLayer a).Le upper)
    (Y : Finset data.incidence.Atom) (inside : Y ⊆ R.atomsThinIio upper)
    (closed : ∀ a ∈ Y, ∀ b ∈ R.atomsThinIio upper, data.incidence.BondAdjacent a b → b ∈ Y)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation
      (Y ∪ R.atomsAtThin upper)) :
    let M := data.incidence
    let A := R.atomsThinIio upper \ Y
    let S := Finset.univ \ A
    ∃ (cuts : List M.Atom) (T : Finset M.Atom) (outside sweep P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun (R.atomsAtThin upper) S cuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S ∧
      sweep.start = S ∧ sweep.remaining = T ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧
      P.start = Finset.univ ∧ P.remaining = T ∧ P.steps = outside.steps ++ sweep.steps ∧
      P.fourCount = outside.fourCount ∧ P.fourCount ≤ M.bondComponentNumber A ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ Y ∪ R.atomsAtThin upper ∧ M.IsForestIn wf.linePathWellFormed.bondOrientation T ∧
      M.NoCTopFixedEndIn T T ∧ Y ⊆ T ∧ M.yfeNoFixedEndIn T (T ∩ Y) ∧
      (∀ a ∈ Y, M.degreeIn T a = 4) ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      ∀ a ∈ R.atomsThinIio upper, ∀ e : M.Edge,
        M.SegmentIntact S e → a ∈ M.segmentAtoms e → M.SegmentIntact T e := by
  intro M A S
  obtain ⟨carrier, entryForest, noTop, keep, free, _entryFour⟩ :=
    q1217_none_component_forest_entry wf.linePathWellFormed full
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts R empty ordered upper allBelow Y inside closed
      wf.linePathWellFormed.bondOrientation forest
  have initialNoTop : M.NoCTopFixedEndIn Finset.univ A := by
    intro p _ _ _ fixed
    rw [M.portForm_univ] at fixed
    exact M.isFull_iff_no_fixedEnd.mp full _ fixed
  obtain ⟨_upSteps, _upFin, _native, outside, _upTrace, _upEmpty, _nativeStart,
    _nativeSteps, _nativeFour, _noB, _no44, outsideStart, outsideEnd,
    _outsideSteps, _outsideFour, budget, outsideShapes, _outsideCuts⟩ :=
    q1215_actual_free_up_original_run data wf regular noTwo wf.linePathWellFormed.bondOrientation A initialNoTop
  obtain ⟨cuts, T, sweep, trace, terminal, sweepStart, sweepEnd, sweepSteps, two,
    zero, _noA, finalTop⟩ := q1217_none_upper_degreeTwo_exists wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts R upper S noTop
  have finalFree := q1217_upper_sweep_lower_noFixed wf.linePathWellFormed wf.parentAcyclic
    regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts R ordered upper trace noTop inside free
  have finalKeep : Y ⊆ T := fun a selected =>
    q1217_upper_sweep_retains_lower R upper trace (Finset.mem_inter.mpr ⟨keep selected, inside selected⟩)
  have four (a : M.Atom) (selected : a ∈ Y) : M.degreeIn T a = 4 :=
    M.yfe_degreeIn_four wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts finalFree
      (Finset.mem_inter.mpr ⟨finalKeep selected, selected⟩)
  have region : T ⊆ Y ∪ R.atomsAtThin upper := carrier ▸ trace.remaining_subset
  have middle : sweep.start = outside.remaining := sweepStart.trans outsideEnd.symm
  let P := outside.appendRun sweep middle
  have cost : P.fourCount = outside.fourCount := by
    change (outside.appendRun sweep middle).fourCount = _
    rw [proposition1217Run.appendRun_fourCount, zero, Nat.add_zero]
  refine ⟨cuts, T, outside, sweep, P, trace, outsideStart, outsideEnd, sweepStart, sweepEnd,
    sweepSteps, two, outsideStart, (outside.appendRun_remaining sweep middle).trans sweepEnd,
    rfl, cost, cost ▸ budget, ?_, region,
    M.opt1_isForestIn_of_subset wf.linePathWellFormed.bondOrientation trace.remaining_subset entryForest,
    finalTop, finalKeep, finalFree, four, ?_, ?_⟩
  · intro sa entry
    change sa ∈ outside.steps ++ sweep.steps at entry
    rcases List.mem_append.mp entry with before | after
    · exact outsideShapes sa before
    · exact Or.inl (two sa after)
  · intro a alive
    rcases Finset.mem_union.mp (region alive) with selected | upperMember
    · rw [four a selected]
      omega
    · exact terminal a (Finset.mem_inter.mpr ⟨upperMember, alive⟩)
  · exact q1217_upper_sweep_preserves_lower_segments wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts R ordered upper trace noTop

end Boltzmann.HardSphere
