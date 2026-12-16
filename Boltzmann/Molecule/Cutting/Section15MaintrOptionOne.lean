module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionOneSweep

/-!
# MAINTR Option 1: actual structural output counts

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 1 and the
structural part of Proposition 15.10, pages 184--185. The literal complete
executor is used, including the two free macros and final direct sweep.
The no-two structural premise stays explicit. The physical Y₁ gain,
good/bad accounting, and Proposition 15.10 as a whole are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- After the central base free cut, the original transversal restrictions
give the precise fixed-end conditions for both terminal sides. -/
theorem section15OptionOne_after_base_fixedEnds
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    (full : M.IsFull) {A : Finset M.Atom} (w : M.Section15TransversalWitness A) :
    M.NoCTopFixedEndIn (Finset.univ \ A) ((Finset.univ \ A) ∩ w.plus) ∧
    M.NoCBottomFixedEndIn (Finset.univ \ A) ((Finset.univ \ A) ∩ w.minus) := by
  have initial := section15Trans_initial_fixedInvariant w full
  have region (B : Finset M.Atom) : (Finset.univ ∩ B) \ A = (Finset.univ \ A) ∩ B := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]
    tauto
  constructor
  · rw [← region]
    apply M.section15Trans_noTop_cut_set path acyclic hC Finset.inter_subset_left initial.noTopPlus
    intro a ha q hq
    exact w.base_not_parent a ha q (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2
  · rw [← region]
    apply M.section15Trans_noBottom_cut_set path acyclic hC Finset.inter_subset_left initial.noBottomMinus
    intro a ha q hq
    exact w.minus_not_parent q (Finset.mem_inter.mp (Finset.mem_sdiff.mp hq).1).2 a
      (Finset.mem_union_left _ ha)

/-- The actual nonempty first free macro emits its sweep before all later
macros and the final direct sweep. This is exact list equality. -/
theorem section15OptionOne_cons_finish_outputs (hC : M.IsCMolecule)
    (S A : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (direction last : Section15SweepDirection)
    (rest : List (Finset M.Atom × Section15SweepDirection)) (nonempty : S ∩ A ≠ ∅) :
    let selection := M.toyCutStateSelection S map A
    let sourceC := map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S)
    let free := data.toyCutOutput wf selection true
    let freeWF := data.toyCutOutput_wellFormed wf selection true
    let freeC := data.toyCutOutput_isCMolecule wf selection true sourceC
    let later := M.section15MacroSweeps hC (S \ A)
      (data.toyCutOutput wf selection false) (data.toyCutOutput_wellFormed wf selection false)
      (M.toyCutStateTransition S map hC wf A) rest
    ((M.section15MacroSweeps hC S data wf map ((A, direction) :: rest)).finish hC last).outputs =
      (free.section15ActualSweep freeWF freeC direction).outputs ++ (later.finish hC last).outputs := by
  dsimp only
  rw [section15MacroSweeps, dite_eq_right nonempty]
  exact List.append_assoc _ _ _

/-- Only the structural incidence part of the Option-1 output claim.
The complete output objects, including repetitions, are counted literally. -/
structure Section15OptionOneCounts (outputs : List MoleculeData) : Prop where
  elementary : ∀ output ∈ outputs, output.incidence.PieceIsElementary Finset.univ Finset.univ
  thirtyThreeB_eq_zero : section15ActualOutputCount
    (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) outputs = 0
  fortyFour_eq_zero : section15ActualOutputCount
    (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) outputs = 0
  four_eq_one : section15ActualOutputCount
    (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs = 1

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Option 1 with a normalized upper transversal side: exactly one four
and no B/44, on the actual central-UP, upper-UP, direct lower-DOWN output.
No physical-goodness or Y₁ gain is inferred. -/
theorem section15MaintrOptionOne_up_counts_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (hC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected) :
    RawIncidence.Section15OptionOneCounts
      (data.section15MaintrOptionOneExecution wf hC w .up).outputs := by
  let M := data.incidence
  let map := M.toyCutInitialStateMap
  let selection := M.toyCutStateSelection Finset.univ map A
  let free := data.toyCutOutput wf selection true
  let freeWF := data.toyCutOutput_wellFormed wf selection true
  let freeC := data.toyCutOutput_isCMolecule wf selection true hC
  let central := free.section15ActualSweep freeWF freeC .up
  let outer := data.toyCutOutput wf selection false
  let outerWF := data.toyCutOutput_wellFormed wf selection false
  let outerMap := M.toyCutStateTransition Finset.univ map hC wf A
  let terminal := (M.section15MacroSweeps hC (Finset.univ \ A) outer outerWF outerMap
    [(w.plus, .up)]).finish hC .down
  have freeMap := M.toyCutStateFreeMap Finset.univ map wf.linePathWellFormed hC wf A (Finset.subset_univ A)
  have freeConnected := M.section15OptionOne_actual_connected wf.linePathWellFormed hC orientation
    (Finset.subset_univ A) connected nonempty free freeWF freeMap
  obtain ⟨centralShapes, centralFour⟩ := free.section15OptionOne_full_sweep freeWF freeC
    (data.section15OptionOne_free_full wf full selection)
    (data.toyCutOutput_noTwoOvSegments wf hC noTwo selection true) freeConnected.1 freeConnected.2 .up
  have fixed := M.section15OptionOne_after_base_fixedEnds wf.linePathWellFormed wf.parentAcyclic hC full w
  have exhausted : A ∩ (Finset.univ \ A) = ∅ := by ext a; simp
  have terminalShapes := M.section15Trans_terminal_outputs wf.linePathWellFormed wf.parentAcyclic hC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached nonempty
    exhausted fixed.1 fixed.2 outer outerWF outerMap
    (data.toyCutOutput_noTwoOvSegments wf hC noTwo selection false)
  have outputs : (data.section15MaintrOptionOneExecution wf hC w .up).outputs =
      central.outputs ++ terminal.outputs := by
    unfold section15MaintrOptionOneExecution
    dsimp only [RawIncidence.section15MaintrOptionOneMacros]
    erw [RawIncidence.Section15MacroSweepResult.finish_cast_outputs]
    exact M.section15OptionOne_cons_finish_outputs hC Finset.univ A data wf map .up .down
      [(w.plus, .up)] (by simpa using Finset.nonempty_iff_ne_empty.mp nonempty)
  rw [outputs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with member | member
    · exact (centralShapes output member).1
    · exact (terminalShapes output member).1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (centralShapes output member).2.1
    · exact (terminalShapes output member).2.2.1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (centralShapes output member).2.2
    · exact (terminalShapes output member).2.2.2
  · rw [RawIncidence.section15ActualOutputCount_append, centralFour,
      RawIncidence.section15ActualOutputCount_zero _ terminal.outputs
        (fun output member => (terminalShapes output member).2.1)]

/-- Literal dual Option 1: central DOWN, lower free DOWN, then direct UP
on the saved upper remainder. The actual molecule data is never reversed. -/
theorem section15MaintrOptionOne_down_counts_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (hC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected) :
    RawIncidence.Section15OptionOneCounts
      (data.section15MaintrOptionOneExecution wf hC w .down).outputs := by
  let M := data.incidence
  let map := M.toyCutInitialStateMap
  let selection := M.toyCutStateSelection Finset.univ map A
  let free := data.toyCutOutput wf selection true
  let freeWF := data.toyCutOutput_wellFormed wf selection true
  let freeC := data.toyCutOutput_isCMolecule wf selection true hC
  let central := free.section15ActualSweep freeWF freeC .down
  let outer := data.toyCutOutput wf selection false
  let outerWF := data.toyCutOutput_wellFormed wf selection false
  let outerMap := M.toyCutStateTransition Finset.univ map hC wf A
  let terminal := (M.section15MacroSweeps hC (Finset.univ \ A) outer outerWF outerMap
    [(w.minus, .down)]).finish hC .up
  have freeMap := M.toyCutStateFreeMap Finset.univ map wf.linePathWellFormed hC wf A (Finset.subset_univ A)
  have freeConnected := M.section15OptionOne_actual_connected wf.linePathWellFormed hC orientation
    (Finset.subset_univ A) connected nonempty free freeWF freeMap
  obtain ⟨centralShapes, centralFour⟩ := free.section15OptionOne_full_sweep freeWF freeC
    (data.section15OptionOne_free_full wf full selection)
    (data.toyCutOutput_noTwoOvSegments wf hC noTwo selection true) freeConnected.1 freeConnected.2 .down
  have fixed := M.section15OptionOne_after_base_fixedEnds wf.linePathWellFormed wf.parentAcyclic hC full w
  have exhausted : A ∩ (Finset.univ \ A) = ∅ := by ext a; simp
  have terminalShapes := M.section15TransUp_terminal_outputs wf.linePathWellFormed wf.parentAcyclic hC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached nonempty
    exhausted fixed.2 fixed.1 outer outerWF outerMap
    (data.toyCutOutput_noTwoOvSegments wf hC noTwo selection false)
  have outputs : (data.section15MaintrOptionOneExecution wf hC w .down).outputs =
      central.outputs ++ terminal.outputs := by
    unfold section15MaintrOptionOneExecution
    dsimp only [RawIncidence.section15MaintrOptionOneMacros]
    erw [RawIncidence.Section15MacroSweepResult.finish_cast_outputs]
    exact M.section15OptionOne_cons_finish_outputs hC Finset.univ A data wf map .down .up
      [(w.minus, .down)] (by simpa using Finset.nonempty_iff_ne_empty.mp nonempty)
  rw [outputs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with member | member
    · exact (centralShapes output member).1
    · exact (terminalShapes output member).1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (centralShapes output member).2.1
    · exact (terminalShapes output member).2.2.1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (centralShapes output member).2.2
    · exact (terminalShapes output member).2.2.2
  · rw [RawIncidence.section15ActualOutputCount_append, centralFour,
      RawIncidence.section15ActualOutputCount_zero _ terminal.outputs
        (fun output member => (terminalShapes output member).2.1)]

/-- The required attached complement is constructed by normalization in
either direction. This closes only the structural Option-1 counts. -/
theorem section15MaintrOptionOne_normalized_counts_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (hC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (direction : RawIncidence.Section15SweepDirection) :
    let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
    RawIncidence.Section15OptionOneCounts
      (data.section15MaintrOptionOneExecution wf hC normalized direction).outputs := by
  cases direction with
  | up =>
      exact data.section15MaintrOptionOne_up_counts_of_noTwo wf hC orientation full noTwo wholeConnected
        _ (data.incidence.section15AttachedPlus_has_bond w) nonempty connected
  | down =>
      exact data.section15MaintrOptionOne_down_counts_of_noTwo wf hC orientation full noTwo wholeConnected
        _ (data.incidence.section15AttachedMinus_has_bond w) nonempty connected

/-- All retained atomless inner/final residuals are included in these
literal counts. Their empty-end or physical bad-molecule contributions
are not inferred from their zero atom count. -/
theorem section15MaintrOptionOne_retained_counts_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (hC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (direction : RawIncidence.Section15SweepDirection) :
    let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
    let result := data.section15MaintrOptionOneExecution wf hC normalized direction
    let retained := result.outputs ++ result.sweepRemainders ++ [result.remainder]
    RawIncidence.section15ActualOutputCount
      (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) retained = 0 ∧
    RawIncidence.section15ActualOutputCount
      (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) retained = 0 ∧
    RawIncidence.section15ActualOutputCount
      (fun R => R.PieceIsFour Finset.univ Finset.univ) retained = 1 := by
  let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
  let result := data.section15MaintrOptionOneExecution wf hC normalized direction
  have counts := data.section15MaintrOptionOne_normalized_counts_of_noTwo wf hC orientation full
    noTwo wholeConnected w nonempty connected direction
  have retained := result.retained_shape_counts
  exact ⟨retained.2.2.1.trans counts.thirtyThreeB_eq_zero,
    retained.2.2.2.trans counts.fortyFour_eq_zero, retained.1.trans counts.four_eq_one⟩

end
end Boltzmann.Molecule.MoleculeData
