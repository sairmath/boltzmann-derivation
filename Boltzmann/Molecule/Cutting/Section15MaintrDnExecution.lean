module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentCore

/-!
# Complete actual MAINTRDN Option 2 execution on original data

Source: arXiv:2408.07818v3, the stated dual of Definition 15.9 Option 2,
page 184. Original lower-seed/degree-two preprocessing is followed by
literal componentwise SELECT2/free-cut/UP, the chosen reversed-control
central run executed on ORIGINAL data, a free lower DOWN sweep, then UP
DIRECTLY on the saved upper remainder. No final extra free cut occurs.
All real emitted outputs and all inner atomless remainders are retained.

Full-carrier, NoTwo, connected-base and nonempty-lower hypotheses remain
explicit. Extra marks are not yet physical Y1. This module proves actual
execution and exhaustion, not Proposition 15.10's counts or goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom)

/-- The exact chosen reverse-control core is executed on the saved
original componentwise outer molecule and its original incidence map. -/
def section15MaintrDnCoreActual :
    data.incidence.ToyCutMainResult
      ((data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
        (A ∪ data.incidence.section15XMinus orientation A)) := by
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  let run := (data.incidence.toyReverse.section15MaintrCoreExecution_spec A
    (data.incidence.section15XMinus orientation A) state.remaining).1
  exact data.section15MaintrDnComponentStage_core_remaining
    wf allC orientation A noTwo extraMarks full w connected lower ▸
      data.incidence.section15MaintrDnCoreActualReplay allC run
        state.data state.wellFormed state.stateMap

/-- Original complete-data Option 2, with the exact source dual operation
order and all saved inner residuals. Reversed incidence chooses only control. -/
def section15MaintrDnOptionTwoExecution : data.incidence.Section15MacroSweepResult ∅ := by
  let preprocess := data.section15MaintrDnPreprocessExecution wf allC orientation A
  let components := data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks
  let core := data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks
  let S := components.finalState.remaining \ (A ∪ data.incidence.section15XMinus orientation A)
  have centralEmpty : A ∩ S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨base, remaining⟩ := Finset.mem_inter.mp member
    exact (Finset.mem_sdiff.mp remaining).2 (Finset.mem_union_left _ base)
  let last := data.incidence.section15MacroSweeps allC S
    core.remainder core.remainderWellFormed core.stateMap [(w.minus, .down)]
  let upper : data.incidence.Section15MacroSweepResult (S ∩ w.plus) :=
    section15TransUpFinalMacro_remaining w centralEmpty ▸ last
  let terminal := upper.finish allC .up
  exact
    { outputs := preprocess.outputs ++ components.outputs ++ core.outputs ++ terminal.outputs
      sweepRemainders := components.sweepRemainders ++ terminal.sweepRemainders
      remainder := terminal.remainder
      outputsWellFormed := by
        intro output member
        rcases List.mem_append.mp member with earlier | last
        · rcases List.mem_append.mp earlier with initial | middle
          · rcases List.mem_append.mp initial with first | second
            · exact preprocess.outputsWellFormed output first
            · exact components.outputsWellFormed output second
          · exact core.outputsWellFormed output middle
        · exact terminal.outputsWellFormed output last
      sweepRemaindersWellFormed := by
        intro output member
        rcases List.mem_append.mp member with initial | last
        · exact components.sweepRemaindersWellFormed output initial
        · exact terminal.sweepRemaindersWellFormed output last
      sweepRemaindersAtomless := by
        intro output member
        rcases List.mem_append.mp member with initial | last
        · exact components.sweepRemaindersAtomless output initial
        · exact terminal.sweepRemaindersAtomless output last
      remainderWellFormed := terminal.remainderWellFormed
      stateMap := terminal.stateMap }

/-- The actual final complete molecule has no atoms; its residual edges
and all earlier inner residuals are not discarded or replaced by emptiness. -/
theorem section15MaintrDnOptionTwoExecution_atomCount :
    (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo
      connected lower extraMarks).remainder.incidence.atomCount = 0 :=
  (data.section15MaintrDnOptionTwoExecution wf allC orientation w full noTwo
    connected lower extraMarks).remainder_atomCount

end
end Boltzmann.Molecule.MoleculeData
