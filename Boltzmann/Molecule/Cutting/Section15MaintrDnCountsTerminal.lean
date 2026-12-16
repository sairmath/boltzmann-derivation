module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreCountsShapes
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsTerminal
public import Boltzmann.Molecule.Cutting.Section15TransUpTerminal

/-!
# Original MAINTRDN terminal boundary invariants and actual outputs

Source: arXiv:2408.07818v3, dual Definition 15.9 Option 2(5) and
Proposition 15.10, pages 184--185. Reversal is used only to prove the
control run's boundary invariant. Both terminal operations act on the
same saved ORIGINAL data: lower free-DOWN, then direct upper-UP.
No terminal shape, output correspondence or physical goodness is assumed.
These are complete-output atom shapes, not native empty-end counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

include full in
/-- Both terminal side conditions follow from the original prefix and
the chosen control run, with the literal original final carrier. -/
theorem section15MaintrDnCore_final_side_marks
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
      (A ∪ data.incidence.section15XMinus orientation A)
    data.incidence.NoCBottomFixedEndIn S (S ∩ w.minus) ∧
      data.incidence.NoCTopFixedEndIn S (S ∩ w.plus) := by
  dsimp only
  let M := data.incidence
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  let steps := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).1
  let fin := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).2
  have before := data.section15MaintrDnCore_initial_removed wf allC orientation (A := A) noTwo extraMarks
  have reverseBefore : Finset.univ \ state.remaining ⊆
      A ∪ M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact before
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining steps fin := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A) state.remaining).1
  have reverseTop := run.plus_noTop (M.toyReverse_linePath wf.linePathWellFormed)
    (M.toyReverse_parentAcyclic wf.parentAcyclic) allC
    (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts)
    (M.toyReverse_bondOrientation orientation) w.toyReverse
    (M.toyReverse.section15MaintrCore_initial_plus_noTop
      (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
      allC full (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
      (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts)
      (M.toyReverse_bondOrientation orientation) w.toyReverse reverseBefore)
  have bottomMark : M.NoCBottomFixedEndIn fin (fin ∩ w.minus) :=
    (M.toyReverse_noCTopFixedEndIn allC _ _).mp reverseTop
  dsimp only [fin] at bottomMark
  rw [data.section15MaintrDnComponentStage_core_remaining wf allC orientation A noTwo extraMarks
    full w connected lower] at bottomMark
  refine ⟨bottomMark, ?_⟩
  apply (M.toyReverse_noCBottomFixedEndIn allC _ _).mp
  apply M.toyReverse.section15MaintrCore_minus_noBottom
    (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
    allC full w.toyReverse
  intro n removed
  by_cases live : n ∈ state.remaining
  · have central : n ∈ A ∪ M.section15XMinus orientation A := by
      by_contra outside
      exact (Finset.mem_sdiff.mp removed).2 (Finset.mem_sdiff.mpr ⟨live, outside⟩)
    rcases Finset.mem_union.mp central with base | closure
    · exact Finset.mem_union_left _ base
    · rw [(M.section15X_oriented_eq orientation wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w).2] at closure
      exact Finset.mem_union_right _ (Finset.mem_inter.mp closure).2
  · have original := before (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, live⟩)
    rw [← M.section15Reverse_XPlusZero orientation A] at original
    rcases Finset.mem_union.mp original with base | seed
    · exact Finset.mem_union_left _ base
    · exact Finset.mem_union_right _ (M.toyReverse.section15Trans_partner_mem_plus
        (M.toyReverse_bondOrientation orientation) w.toyReverse seed)

/-- The exact original free lower-DOWN and direct upper-UP outputs are
elementary and contribute no Four, B, or forty-four. -/
theorem section15MaintrDn_terminal_outputs
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
      (A ∪ data.incidence.section15XMinus orientation A)
    let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
    ∀ output ∈ ((data.incidence.section15MacroSweeps allC S core.remainder core.remainderWellFormed
      core.stateMap [(w.minus, .down)]).finish allC .up).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  dsimp only
  obtain ⟨bottomMark, topMark⟩ := data.section15MaintrDnCore_final_side_marks
    wf allC orientation w full noTwo extraMarks connected lower
  apply data.incidence.section15TransUp_terminal_outputs wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached nonempty
    _ bottomMark topMark _ _ _
    (data.section15MaintrDnCore_actual_noTwo wf allC orientation w full noTwo connected lower extraMarks).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a member
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).2).2
    (Finset.mem_union_left _ (Finset.mem_inter.mp member).1)

end
end Boltzmann.Molecule.MoleculeData
