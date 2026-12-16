module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateProper
public import Boltzmann.Molecule.Cutting.Section15MacroSweeps
public import Boltzmann.Molecule.Cutting.Section15TransFinalNoTwo

/-!
# Section 15: one literal componentwise SELECT2/cut-S/DOWN operation

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
The recorded current molecule and original-state map determine the genuine
free working macro and its SELECT2 output. Only the decoded selected atoms
are physically cut as free; DOWN is applied to that actual free output.
Execution returns the saved outer fixed branch and retains DOWN's complete
atomless remainder. The working macro is not an additional physical cut.

The marked set is a general supplied set, not a theorem identifying the
paper's weak-degeneracy set Y1. No good/bad or numerical output count is
claimed. The standard structural no-two condition remains explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One recorded genuine current carrier. The requested component is
intersected with its literal surviving state before SELECT2 is evaluated. -/
structure Section15MaintrComponentSelection (M : RawIncidence) where
  before : Finset M.Atom
  carrier : MoleculeData
  wellFormed : carrier.WellFormed
  stateMap : (M.toyRefinementPiece before before).ToyCutIncidenceMap carrier.incidence
  requested : Finset M.Atom
  marks : Finset M.Atom

namespace Section15MaintrComponentSelection
variable {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)

/-- The actual current component carrier, retaining original atoms. -/
def component : Finset M.Atom := entry.before ∩ entry.requested

/-- The literal output of SELECT2 on this actual component's free working macro. -/
def selected (path : M.LinePathWellFormed) (allC : M.IsCMolecule) : Finset M.Atom :=
  M.section15Select2MacroOriginalOutput entry.before entry.stateMap path allC entry.wellFormed
    entry.component Finset.inter_subset_left (entry.marks ∩ entry.component)

theorem selected_subset (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    entry.selected path allC ⊆ entry.component :=
  M.section15Select2MacroOriginalOutput_subset entry.before entry.stateMap path allC
    entry.wellFormed entry.component Finset.inter_subset_left _

/-- All current degree-three atoms in the processed component are actually selected. -/
theorem degreeThree_seed (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    (entry.component.filter fun n => M.degreeIn entry.before n = 3) ⊆ entry.selected path allC :=
  M.section15Select2MacroOriginalOutput_state_seed entry.before entry.stateMap path allC
    entry.wellFormed entry.component Finset.inter_subset_left _

/-- Every supplied marked atom still present in the component is selected. -/
theorem marks_seed (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    entry.marks ∩ entry.component ⊆ entry.selected path allC :=
  M.section15Select2MacroOriginalOutput_marked entry.before entry.stateMap path allC
    entry.wellFormed entry.component Finset.inter_subset_left _ Finset.inter_subset_right

/-- The real cut-S/DOWN branch, returning its saved outer current state.
Empty selected sets do nothing, so no extraneous empty free cut is made. -/
def cutDown (path : M.LinePathWellFormed) (allC : M.IsCMolecule) :
    M.Section15MacroSweepResult (entry.before \ entry.selected path allC) :=
  if empty : entry.selected path allC = ∅ then
    { outputs := []
      sweepRemainders := []
      remainder := entry.carrier
      outputsWellFormed := by simp
      sweepRemaindersWellFormed := by simp
      sweepRemaindersAtomless := by simp
      remainderWellFormed := entry.wellFormed
      stateMap := by simpa only [empty, Finset.sdiff_empty] using entry.stateMap }
  else
    let currentC := entry.stateMap.isCMolecule
      (M.toyRefinementPiece_isCMolecule allC entry.before entry.before)
    let selected := M.toyCutStateSelection entry.before entry.stateMap (entry.selected path allC)
    let free := entry.carrier.toyCutOutput entry.wellFormed selected true
    let freeWF := entry.carrier.toyCutOutput_wellFormed entry.wellFormed selected true
    let freeC := entry.carrier.toyCutOutput_isCMolecule entry.wellFormed selected true currentC
    let sweep := free.section15ActualSweep freeWF freeC .down
    { outputs := sweep.outputs
      sweepRemainders := [sweep.remainder]
      remainder := entry.carrier.toyCutOutput entry.wellFormed selected false
      outputsWellFormed := sweep.outputsWellFormed
      sweepRemaindersWellFormed := by
        intro output member
        exact (List.mem_singleton.mp member) ▸ sweep.remainderWellFormed
      sweepRemaindersAtomless := by
        intro output member
        exact (List.mem_singleton.mp member) ▸ free.section15ActualSweep_atomCount freeWF freeC .down
      remainderWellFormed := entry.carrier.toyCutOutput_wellFormed entry.wellFormed selected false
      stateMap := M.toyCutStateTransition entry.before entry.stateMap allC entry.wellFormed
        (entry.selected path allC) }

/-- The saved outer state inherits no-two directly through the actual fixed output. -/
theorem cutDown_remainder_noTwo (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments) :
    (entry.cutDown path allC).remainder.incidence.NoTwoOvSegments := by
  unfold cutDown
  split_ifs with empty
  · exact noTwo
  · exact entry.carrier.toyCutOutput_noTwoOvSegments entry.wellFormed
      (entry.stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC entry.before entry.before))
      noTwo _ false

end Section15MaintrComponentSelection

end
end Boltzmann.Molecule.RawIncidence
