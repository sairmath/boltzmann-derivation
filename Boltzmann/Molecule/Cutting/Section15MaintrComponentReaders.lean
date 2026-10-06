module

public import Boltzmann.Molecule.Cutting.Section15OptionOneFullReaders
public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponent

/-!
# Index-preserving source readers on actual componentwise SELECT2 sweeps

Source: Definition 15.9 Option 2(2), page 184, and its MAINTRDN dual.
Each selected free branch uses its literal cut reader, each sweep keeps
its ordered output readers and full atomless remainder, and the next
component receives the actual saved fixed-branch reader. Equal molecule
values at different list positions are not identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15MaintrComponentSelection
variable {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)

/-- Literal free/sweep/fixed readers for this exact SELECT2 choice. -/
def readCut (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d entry.carrier.incidence) :
    Section15MacroReadResult source d :=
  if entry.selected path allC = ∅ then ⟨[], [], ⟨entry.carrier, reader⟩⟩ else
    let currentC := entry.stateMap.isCMolecule
      (M.toyRefinementPiece_isCMolecule allC entry.before entry.before)
    let selected := M.toyCutStateSelection entry.before entry.stateMap (entry.selected path allC)
    let free := entry.carrier.toyCutOutput entry.wellFormed selected true
    let freeWF := entry.carrier.toyCutOutput_wellFormed entry.wellFormed selected true
    let freeC := entry.carrier.toyCutOutput_isCMolecule entry.wellFormed selected true currentC
    let freeReader := entry.carrier.toyCutOutputReader entry.wellFormed selected true d ∘ reader
    ⟨free.section15SweepReadOutputsFrom freeWF freeC direction source d freeReader,
      [free.section15SweepReadRemainderFrom freeWF freeC direction source d freeReader],
      ⟨entry.carrier.toyCutOutput entry.wellFormed selected false,
        entry.carrier.toyCutOutputReader entry.wellFormed selected false d ∘ reader⟩⟩

/-- Forgetting the DOWN reader decoration recovers all three exact data fields. -/
theorem readCut_down_forget (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d entry.carrier.incidence) :
    (entry.readCut path allC .down source d reader).forget =
      (entry.cutDown path allC).dataFields := by
  unfold readCut cutDown
  split_ifs <;> simp only [Section15MacroReadResult.forget,
    Section15MacroSweepResult.dataFields, List.map_nil, List.map_cons,
    MoleculeData.section15SweepReadOutputsFrom_forget,
    MoleculeData.section15SweepReadRemainderFrom_forget]

/-- The UP dual preserves its own actual UP outputs and residual, not DOWN's. -/
theorem readCut_up_forget (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d entry.carrier.incidence) :
    (entry.readCut path allC .up source d reader).forget =
      (entry.cutUp path allC).dataFields := by
  by_cases empty : entry.selected path allC = ∅
  all_goals simp [readCut, cutUp, cutDown, empty,
    Section15MacroReadResult.forget,
    Section15MacroSweepResult.dataFields, List.map_nil, List.map_cons,
    MoleculeData.section15SweepReadOutputsFrom_forget,
    MoleculeData.section15SweepReadRemainderFrom_forget]

end Section15MaintrComponentSelection

/-- Ordered per-position readers, following exactly the existing actual
component executor and the saved fixed-coordinate reader at every step. -/
def section15MaintrComponentReadLists (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (direction : Section15SweepDirection) (d : ℕ)
    (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    List (ToyCutReadOutput M d) × List (ToyCutReadOutput M d) :=
  match parts with
  | [] => ([], [])
  | C :: rest =>
    let entry := state.selection C marks
    let step := entry.readCut path allC direction M d reader.read
    let later := M.section15MaintrComponentReadLists layers path allC marks direction d
      (state.advance path allC C marks) (reader.componentAdvance path allC C marks) rest
    (step.outputs ++ later.1, step.sweepRemainders ++ later.2)
termination_by parts.length

/-- The actual MAINTRUP component lists are recovered in exact source order. -/
theorem section15MaintrComponentReadLists_down_forget (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (d : ℕ) (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    let read := M.section15MaintrComponentReadLists layers path allC marks .down d state reader parts
    let result := M.section15MaintrComponentExecute path allC marks state parts
    read.1.map Sigma.fst = result.outputs ∧ read.2.map Sigma.fst = result.sweepRemainders := by
  induction parts generalizing state with
  | nil => simp only [section15MaintrComponentReadLists, section15MaintrComponentExecute,
      List.map_nil, and_self]
  | cons C rest ih =>
    have step := (state.selection C marks).readCut_down_forget path allC M d reader.read
    have outputs := congrArg Prod.fst step
    have residuals := congrArg (fun fields => fields.2.1) step
    have later := ih (state.advance path allC C marks) (reader.componentAdvance path allC C marks)
    simp only [section15MaintrComponentReadLists, section15MaintrComponentExecute,
      List.map_append, later.1, later.2]
    exact ⟨congrArg (fun xs => xs ++ _) outputs, congrArg (fun xs => xs ++ _) residuals⟩

/-- The MAINTRDN dual recovers its actual UP component lists position by position. -/
theorem section15MaintrComponentReadLists_up_forget (M : RawIncidence) (layers : LayerData M)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (d : ℕ) (state : M.Section15MaintrComponentState)
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (parts : List (Finset M.Atom)) :
    let read := M.section15MaintrComponentReadLists layers path allC marks .up d state reader parts
    let result := M.section15MaintrDnComponentExecute path allC marks state parts
    read.1.map Sigma.fst = result.outputs ∧ read.2.map Sigma.fst = result.sweepRemainders := by
  induction parts generalizing state with
  | nil => simp only [section15MaintrComponentReadLists, section15MaintrDnComponentExecute,
      List.map_nil, and_self]
  | cons C rest ih =>
    have step := (state.selection C marks).readCut_up_forget path allC M d reader.read
    have outputs := congrArg Prod.fst step
    have residuals := congrArg (fun fields => fields.2.1) step
    have later := ih (state.advance path allC C marks) (reader.componentAdvance path allC C marks)
    simp only [section15MaintrComponentReadLists, section15MaintrDnComponentExecute,
      List.map_append, later.1, later.2]
    exact ⟨congrArg (fun xs => xs ++ _) outputs, congrArg (fun xs => xs ++ _) residuals⟩

end
end Boltzmann.Molecule.RawIncidence
