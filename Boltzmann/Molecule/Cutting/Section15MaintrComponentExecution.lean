module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCut
public import Boltzmann.Molecule.Cutting.Section15MaintrComponents

/-!
# Section 15: recorded actual componentwise SELECT2/cut-S/DOWN execution

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
Each step computes SELECT2 on that step's actual saved outer carrier,
executes its selected free cut and DOWN, and passes the resulting outer
carrier to the next step. Its recorded entry stores the actual molecule
and original incidence map. The run relation includes the exact emitted
output and atomless-remainder lists; no arbitrary list of claimed outputs
is substituted. Every inner atomless remainder is retained.

This generic executor accepts an ordered list of requested components.
The companion component specification proves that a complete disjoint
component list remains intact until each member is processed. No equality
with an independently chosen global SELECT2 run is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A complete actual current molecule with its original-state map and
the structural no-two input propagated from preceding actual cuts. -/
structure Section15MaintrComponentState (M : RawIncidence) where
  remaining : Finset M.Atom
  data : MoleculeData
  wellFormed : data.WellFormed
  stateMap : (M.toyRefinementPiece remaining remaining).ToyCutIncidenceMap data.incidence
  noTwo : data.incidence.NoTwoOvSegments

namespace Section15MaintrComponentState
variable {M : RawIncidence} (state : M.Section15MaintrComponentState)

/-- The literal working-macro input at this step, including its saved original labels. -/
def selection (component marks : Finset M.Atom) : M.Section15MaintrComponentSelection :=
  ⟨state.remaining, state.data, state.wellFormed, state.stateMap, component, marks⟩

/-- Advance only through the selected free cut's saved outer fixed branch;
the free branch is actually processed by DOWN inside `cutDown`. -/
def advance (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (component marks : Finset M.Atom) : M.Section15MaintrComponentState :=
  let entry := state.selection component marks
  let step := entry.cutDown path allC
  { remaining := state.remaining \ entry.selected path allC
    data := step.remainder
    wellFormed := step.remainderWellFormed
    stateMap := step.stateMap
    noTwo := entry.cutDown_remainder_noTwo path allC state.noTwo }

end Section15MaintrComponentState

/-- A computed actual execution result. Certificates describe constructed
objects; none of these fields is required as a source-result hypothesis. -/
structure Section15MaintrComponentResult (M : RawIncidence) where
  finalState : M.Section15MaintrComponentState
  entries : List M.Section15MaintrComponentSelection
  outputs : List MoleculeData
  sweepRemainders : List MoleculeData
  outputsWellFormed : ∀ output ∈ outputs, output.WellFormed
  sweepRemaindersWellFormed : ∀ output ∈ sweepRemainders, output.WellFormed
  sweepRemaindersAtomless : ∀ output ∈ sweepRemainders, output.incidence.atomCount = 0

/-- Direct recursive source-order execution. SELECT2 for each requested
component is evaluated on the current complete outer molecule, not on a
stale initial state and not by equating unrelated noncomputable choices. -/
def section15MaintrComponentExecute (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (components : List (Finset M.Atom)) : M.Section15MaintrComponentResult :=
  match components with
  | [] => ⟨state, [], [], [], by simp, by simp, by simp⟩
  | component :: rest =>
    let entry := state.selection component marks
    let step := entry.cutDown path allC
    let later := M.section15MaintrComponentExecute path allC marks
      (state.advance path allC component marks) rest
    { finalState := later.finalState
      entries := entry :: later.entries
      outputs := step.outputs ++ later.outputs
      sweepRemainders := step.sweepRemainders ++ later.sweepRemainders
      outputsWellFormed := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact step.outputsWellFormed output member
        · exact later.outputsWellFormed output member
      sweepRemaindersWellFormed := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact step.sweepRemaindersWellFormed output member
        · exact later.sweepRemaindersWellFormed output member
      sweepRemaindersAtomless := by
        intro output member
        rcases List.mem_append.mp member with member | member
        · exact step.sweepRemaindersAtomless output member
        · exact later.sweepRemaindersAtomless output member }
termination_by components.length

/-- Literal execution relation: every stage uses the actual preceding
saved carrier and appends exactly its real DOWN outputs and remainder. -/
inductive Section15MaintrComponentRun (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (marks : Finset M.Atom) :
    M.Section15MaintrComponentState → List (Finset M.Atom) →
      List M.Section15MaintrComponentSelection → List MoleculeData →
      List MoleculeData → M.Section15MaintrComponentState → Prop
  | nil (state) : Section15MaintrComponentRun M path allC marks state [] [] [] [] state
  | cons (state : M.Section15MaintrComponentState) (component : Finset M.Atom)
      {rest : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
      {outputs residuals : List MoleculeData} {fin : M.Section15MaintrComponentState} :
      Section15MaintrComponentRun M path allC marks
        (state.advance path allC component marks) rest entries outputs residuals fin →
      Section15MaintrComponentRun M path allC marks state (component :: rest)
        (state.selection component marks :: entries)
        (((state.selection component marks).cutDown path allC).outputs ++ outputs)
        (((state.selection component marks).cutDown path allC).sweepRemainders ++ residuals) fin

/-- The chosen executor is a literal actual run with its own recorded
entries, output list, atomless residuals and final saved current state. -/
theorem section15MaintrComponentExecute_run (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (components : List (Finset M.Atom)) :
    let result := M.section15MaintrComponentExecute path allC marks state components
    M.Section15MaintrComponentRun path allC marks state components result.entries
      result.outputs result.sweepRemainders result.finalState := by
  induction components generalizing state with
  | nil => simpa only [section15MaintrComponentExecute] using
      (Section15MaintrComponentRun.nil (M := M) (path := path) (allC := allC) (marks := marks) state)
  | cons component rest ih =>
    simpa only [section15MaintrComponentExecute] using
      (Section15MaintrComponentRun.cons state component (ih (state.advance path allC component marks)))

namespace Section15MaintrComponentRun
variable {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
  {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
  {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
  {outputs residuals : List MoleculeData}

/-- Each requested component is processed exactly once in the specified order. -/
theorem requested (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) : entries.map (·.requested) = components := by
  induction run with
  | nil => rfl
  | cons state component _ ih => simp only [List.map_cons, Section15MaintrComponentState.selection, ih]

/-- The final atom carrier is the exact fold of the actual recorded selected sets. -/
theorem remaining (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) :
    fin.remaining = entries.foldl (fun S entry => S \ entry.selected path allC) state.remaining := by
  induction run with
  | nil => rfl
  | cons state component _ ih => exact ih

/-- The executor never creates or replaces an original surviving atom. -/
theorem remaining_subset (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) : fin.remaining ⊆ state.remaining := by
  induction run with
  | nil => exact Finset.Subset.refl _
  | cons state component _ ih => exact ih.trans Finset.sdiff_subset

end Section15MaintrComponentRun

end
end Boltzmann.Molecule.RawIncidence
