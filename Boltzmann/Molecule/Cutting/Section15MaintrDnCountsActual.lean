module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnPreprocessCounts
public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentCountsActual
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCountsTerminal

/-!
# Structural counts of the full actual MAINTRDN Option 2 execution

Locked source: arXiv:2408.07818v3, dual Definition 15.9 Option 2 and
Proposition 15.10, pages 184--185. The original executor emits preprocessing,
componentwise selected UP, central core, and terminal free-DOWN/direct-UP
outputs in exactly this order. Their actual shape counts give the printed
four upper bound and exclude forty-four. The literal thirty-three lower
bound and physical Y1/goodness are separate obligations, not conclusions
of this structural theorem. Original NoTwo remains an explicit internal
source prerequisite. Native empty-end components are not classified by
the elementary atom-shape predicate.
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
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom)

/-- Exact output order of all four physical stages, retaining the actual
last free-DOWN/direct-UP execution and no extra cut of the upper side. -/
theorem section15MaintrDnOptionTwo_outputs :
    let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
      (A ∪ data.incidence.section15XMinus orientation A)
    let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
    let terminal := (data.incidence.section15MacroSweeps allC S core.remainder core.remainderWellFormed
      core.stateMap [(w.minus, .down)]).finish allC .up
    (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower extraMarks).outputs =
      (data.section15MaintrDnPreprocessExecution wf allC orientation A).outputs ++
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).outputs ++
      core.outputs ++ terminal.outputs := by
  unfold section15MaintrDnOptionTwoExecution
  dsimp only
  erw [Section15MacroSweepResult.finish_cast_outputs]
  rfl

/-- Structural part of the source estimate (15.8), measured on the full
actual output list. The supplied marks have not been identified with Y1. -/
theorem section15MaintrDnOptionTwo_structural_counts_of_noTwo
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    let outputs := (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo
      connected lower extraMarks).outputs
    (∀ output ∈ outputs, output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
      section15ActualOutputCount (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) outputs = 0 ∧
      (section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs : ℤ) ≤
        (data.incidence.section15XMinusZero orientation A).card + extraMarks.card +
          data.incidence.recollisionNumber orientation A := by
  let M := data.incidence
  let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ M.section15XMinus orientation A)
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
  let terminal := (M.section15MacroSweeps allC S core.remainder core.remainderWellFormed
    core.stateMap [(w.minus, .down)]).finish allC .up
  have initial := data.section15MaintrDnPreprocess_actual_shapes_four_le wf allC orientation w full
  have components := data.section15MaintrDnComponentStage_actual_shapes wf allC orientation noTwo extraMarks full w
  have componentFour := data.section15MaintrDnComponentStage_four_le_marks_rank wf allC orientation noTwo extraMarks full w
  have central := data.section15MaintrDnCore_actual_elementary_four_count wf allC orientation w full noTwo connected lower extraMarks
  have central44 := data.section15MaintrDnCore_actual_fortyFour_count wf allC orientation w full noTwo connected lower extraMarks
  have last := data.section15MaintrDn_terminal_outputs wf allC orientation w full noTwo extraMarks connected lower
    wholeConnected nonempty attached
  dsimp only
  rw [data.section15MaintrDnOptionTwo_outputs wf allC orientation w full noTwo connected lower extraMarks]
  refine ⟨?_, ?_, ?_⟩
  · intro output member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · exact (initial.1 output member).1
        · exact (components output member).1
      · exact central.1 output member
    · exact (last output member).1
  · rw [section15ActualOutputCount_append, section15ActualOutputCount_append,
      section15ActualOutputCount_append, central44,
      section15ActualOutputCount_zero _ _ (fun output member => (initial.1 output member).2.2),
      section15ActualOutputCount_zero _ _ (fun output member => (components output member).2.2),
      section15ActualOutputCount_zero _ _ (fun output member => (last output member).2.2.2)]
  · rw [section15ActualOutputCount_append, section15ActualOutputCount_append,
      section15ActualOutputCount_append, central.2,
      section15ActualOutputCount_zero _ _ (fun output member => (last output member).2.1)]
    have initialBound : (section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
        (data.section15MaintrDnPreprocessExecution wf allC orientation A).outputs : ℤ) ≤
        (M.section15XMinusZero orientation A).card := by exact_mod_cast initial.2
    push_cast
    dsimp only [M] at initialBound
    omega

/-- Any B-shaped output of the complete actual algorithm is literally an
output of its core, since all other physical stages exclude B. This is a
membership statement, not a physical-goodness certificate. -/
theorem section15MaintrDnOptionTwo_thirtyThreeB_mem_core
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1)
    {output : MoleculeData}
    (member : output ∈ (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo
      connected lower extraMarks).outputs)
    (shape : output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    output ∈ (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs := by
  rw [data.section15MaintrDnOptionTwo_outputs wf allC orientation w full noTwo connected lower extraMarks] at member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact False.elim (((data.section15MaintrDnPreprocess_actual_shapes_four_le wf allC orientation w full).1
          output member).2.1 shape)
      · exact False.elim ((data.section15MaintrDnComponentStage_actual_shapes wf allC orientation noTwo extraMarks full w
          output member).2.1 shape)
    · exact member
  · exact False.elim ((data.section15MaintrDn_terminal_outputs wf allC orientation w full noTwo extraMarks connected lower
      wholeConnected nonempty attached output member).2.2.1 shape)

/-- The same quantitative four bound and zero forty-four count include
all retained inner and final residual molecule values. They are retained,
not deleted or replaced by a count-equivalent carrier. -/
theorem section15MaintrDnOptionTwo_retained_structural_counts_of_noTwo
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.minus, ∃ b : data.incidence.AtomIn w.minus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.minus a b ∧ data.incidence.Parent c b.1) :
    let result := data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo connected lower extraMarks
    let retained := result.outputs ++ result.sweepRemainders ++ [result.remainder]
    section15ActualOutputCount (fun R => R.PieceIsFortyFour Finset.univ Finset.univ) retained = 0 ∧
      (section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) retained : ℤ) ≤
        (data.incidence.section15XMinusZero orientation A).card + extraMarks.card +
          data.incidence.recollisionNumber orientation A := by
  dsimp only
  have shapes := data.section15MaintrDnOptionTwo_structural_counts_of_noTwo wf allC orientation w full noTwo
    connected lower extraMarks wholeConnected nonempty attached
  have transport := (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo
    connected lower extraMarks).retained_shape_counts
  rw [transport.1, transport.2.2.2]
  exact shapes.2

end
end Boltzmann.Molecule.MoleculeData
