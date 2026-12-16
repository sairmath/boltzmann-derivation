module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCore
public import Boltzmann.Molecule.Cutting.Section15MacroSweeps

/-!
# Actual MAINTRUP Option 2 through its final two sides

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2, page 184.
The genuine preprocessing and componentwise SELECT2/free-cut/DOWN prefix
is followed on its saved outer molecule by the same chosen central core.
After its proved exhaustion, the remaining upper side is cut as free and
swept by UP, then DOWN acts directly on the saved lower remainder.
All actual outputs and all inner residual values are retained.

The full-carrier, NoTwo, connected-base and nonempty-upper prerequisites
are explicit. Extra marks are not the physical Y1 set. This constructs
the complete actual execution in that context; it does not prove source
goodness, the quantitative Proposition 15.10, or the general MAINTRDN
Option 2 statement by merely reversing a control relation.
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
  (upper : (data.incidence.section15XPlus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom)

/-- The actual central replay starts at the saved componentwise outer
state and has the derived exact original surviving carrier. -/
def section15MaintrUpCoreActual :
    data.incidence.ToyCutMainResult
      ((data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
        (A ∪ data.incidence.section15XPlus orientation A)) := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  let run := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  exact data.section15MaintrComponentStage_core_remaining
    wf allC orientation A noTwo extraMarks full w connected upper ▸
      data.incidence.section15MaintrCore_actual_replay allC run
        state.data state.wellFormed state.stateMap

/-- The complete actual Option-2 execution in the nonempty-upper source
application. No extra free cut of the final lower remainder is inserted. -/
def section15MaintrUpOptionTwoExecution : data.incidence.Section15MacroSweepResult ∅ := by
  let first := data.section15MaintrComponentPrefix wf allC orientation A noTwo extraMarks
  let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks
  let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
    (A ∪ data.incidence.section15XPlus orientation A)
  have centralEmpty : A ∩ S = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨base, remaining⟩ := Finset.mem_inter.mp member
    exact (Finset.mem_sdiff.mp remaining).2 (Finset.mem_union_left _ base)
  let last := data.incidence.section15MacroSweeps allC S
    core.remainder core.remainderWellFormed core.stateMap [(w.plus, .up)]
  let lower : data.incidence.Section15MacroSweepResult (S ∩ w.minus) :=
    section15TransDnFinalMacro_remaining w centralEmpty ▸ last
  let terminal := lower.finish allC .down
  exact
    { outputs := first.outputs ++ core.outputs ++ terminal.outputs
      sweepRemainders := first.sweepRemainders ++ terminal.sweepRemainders
      remainder := terminal.remainder
      outputsWellFormed := by
        intro output member
        rcases List.mem_append.mp member with earlier | last
        · rcases List.mem_append.mp earlier with initial | middle
          · exact first.outputsWellFormed output initial
          · exact core.outputsWellFormed output middle
        · exact terminal.outputsWellFormed output last
      sweepRemaindersWellFormed := by
        intro output member
        rcases List.mem_append.mp member with initial | last
        · exact first.sweepRemaindersWellFormed output initial
        · exact terminal.sweepRemaindersWellFormed output last
      sweepRemaindersAtomless := by
        intro output member
        rcases List.mem_append.mp member with initial | last
        · exact first.sweepRemaindersAtomless output initial
        · exact terminal.sweepRemaindersAtomless output last
      remainderWellFormed := terminal.remainderWellFormed
      stateMap := terminal.stateMap }

/-- Exact exhaustion concerns the actual final molecule, not a chosen
empty substitute. It says nothing by itself about empty-edge components. -/
theorem section15MaintrUpOptionTwoExecution_atomCount :
    (data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo
      connected upper extraMarks).remainder.incidence.atomCount = 0 :=
  (data.section15MaintrUpOptionTwoExecution wf allC orientation w full noTwo
    connected upper extraMarks).remainder_atomCount

end
end Boltzmann.Molecule.MoleculeData
