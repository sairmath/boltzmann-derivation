module

public import Boltzmann.Molecule.Cutting.Section15TransUpCounts
public import Boltzmann.Molecule.Cutting.Section15TransUpTerminal
public import Boltzmann.Molecule.Cutting.Section15TransProposition156

/-!
# Proposition 15.6 dual counts on the full actual TRANSUP execution

Locked source: arXiv:2408.07818v3, Definition 15.5 and Proposition 15.6,
printed page 182. The central replay, free lower DOWN sweep, and direct
upper UP sweep are the already constructed actual execution on original
complete molecule data. Only the source control and local graph arguments
use direction reversal. The original lower two-connection set is fixed
before the first cut, and all counted outputs retain their actual carriers.

The explicit no-two-ov-segments prerequisite is internal structural input,
not a permitted external collision theorem or a proof from bare physical
admissibility. The A/B incidence distinction is not physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The printed dual counts on actual complete outputs and the original
lower two-connection carrier. No resulting shape or count is an input. -/
structure Section15TransUpCounts (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (outputs : List MoleculeData) : Prop where
  elementary : ∀ output ∈ outputs,
    output.incidence.PieceIsElementary Finset.univ Finset.univ
  thirtyThreeB_eq_zero : section15ActualOutputCount
    (fun R => R.PieceIsThirtyThreeB Finset.univ Finset.univ) outputs = 0
  fortyFour_eq_zero : section15ActualOutputCount
    (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) outputs = 0
  four_eq_one : section15ActualOutputCount
    (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs = 1
  thirtyThreeA_lower_bound :
    ((M.section15XMinusZero orientation A).card : ℚ) / 2 -
      M.recollisionNumber orientation A - 1 ≤
      (section15ActualOutputCount (fun R => R.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs : ℚ)

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The dual Proposition-15.6 conclusions concern the exact full actual
executor, with both terminal sweeps on the original output data. -/
theorem section15TransUp_proposition156_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.val)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    {fin : data.incidence.toyReverse.Section15TransState}
    {steps : List (data.incidence.toyReverse.Section15TransState × Finset data.incidence.Atom)}
    (run : data.incidence.Section15TransUpPrefixRun orientation A
      data.incidence.toyReverse.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    data.incidence.Section15TransUpCounts orientation A
      (data.section15TransUpExecutionFromPrefix wf allC w run exhausted).outputs := by
  let M := data.incidence
  let first := M.section15TransUp_actual_replay allC run data wf M.toyCutInitialStateMap
  let lower := M.section15MacroSweeps allC fin.remaining first.remainder
    first.remainderWellFormed first.stateMap [(w.minus, .down)]
  let terminal := lower.finish allC .up
  have outputs : (data.section15TransUpExecutionFromPrefix wf allC w run exhausted).outputs =
      first.outputs ++ terminal.outputs := by
    unfold section15TransUpExecutionFromPrefix
    dsimp only
    erw [RawIncidence.Section15MacroSweepResult.finish_cast_outputs]
    rfl
  obtain ⟨central, four, pairs⟩ := data.section15TransUp_initial_actual_summary wf allC
    orientation full noTwo w nonempty connected run exhausted
  have reverseRun : M.toyReverse.Section15TransDnPrefixRun (M.toyReverse_bondOrientation orientation)
      A M.toyReverse.section15InitialTransState steps fin := by
    simpa only [RawIncidence.Section15TransDnPrefixRun, M.section15Reverse_XPlusZero orientation A] using run
  obtain ⟨anchor, invariant⟩ := reverseRun.fixedInvariant
    (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
    allC (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) (M.toyReverse_bondOrientation orientation)
    (RawIncidence.section15Trans_initial_fixedInvariant w.toyReverse full)
  have noBottom := (M.toyReverse_noCTopFixedEndIn allC _ _).mp invariant.noTopPlus
  have noTop := (M.toyReverse_noCBottomFixedEndIn allC _ _).mp invariant.noBottomMinus
  have terminalShapes := M.section15TransUp_terminal_outputs wf.linePathWellFormed wf.parentAcyclic
    allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached
    nonempty exhausted noBottom noTop first.remainder first.remainderWellFormed first.stateMap
    (M.section15TransUpRun_actual_replay_remainder_noTwo allC run data wf M.toyCutInitialStateMap noTwo)
  rw [outputs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with member | member
    · exact (central output member).1
    · exact (terminalShapes output member).1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (central output member).2.1
    · exact (terminalShapes output member).2.2.1
  · apply RawIncidence.section15ActualOutputCount_zero
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (central output member).2.2
    · exact (terminalShapes output member).2.2.2
  · rw [RawIncidence.section15ActualOutputCount_append, four,
      RawIncidence.section15ActualOutputCount_zero _ terminal.outputs
        (fun output member => (terminalShapes output member).2.1)]
  · rw [RawIncidence.section15ActualOutputCount_append, Nat.cast_add]
    exact le_trans pairs (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Normalizing the lower complement and constructing the central prefix
produces a complete original-data TRANSUP execution with all printed dual
counts. No output list, terminal invariant, or final count is postulated. -/
theorem section15TransUp_exists_proposition156_of_noTwo (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected) :
    ∃ steps fin,
      ∃ run : data.incidence.Section15TransUpPrefixRun orientation A
        data.incidence.toyReverse.section15InitialTransState steps fin,
      ∃ exhausted : A ∩ fin.remaining = ∅,
      steps.length ≤ 2 * data.incidence.atomCount + 1 ∧
      data.incidence.Section15TransUpCounts orientation A
        (data.section15TransUpExecutionFromPrefix wf allC
          (data.incidence.section15NormalizeTransversalBelow w) run exhausted).outputs ∧
      (data.section15TransUpExecutionFromPrefix wf allC
        (data.incidence.section15NormalizeTransversalBelow w) run exhausted).remainder.incidence.atomCount = 0 := by
  let normalized := data.incidence.section15NormalizeTransversalBelow w
  obtain ⟨steps, fin, run, exhausted, length, _, _⟩ :=
    RawIncidence.section15TransUp_exists_complete_prefix wf.linePathWellFormed wf.parentAcyclic
      allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation normalized full
  exact ⟨steps, fin, run, exhausted, length,
    data.section15TransUp_proposition156_of_noTwo wf allC orientation full noTwo wholeConnected
      normalized (data.incidence.section15AttachedMinus_has_bond w) nonempty connected run exhausted,
    (data.section15TransUpExecutionFromPrefix wf allC normalized run exhausted).remainder_atomCount⟩

end
end Boltzmann.Molecule.MoleculeData
