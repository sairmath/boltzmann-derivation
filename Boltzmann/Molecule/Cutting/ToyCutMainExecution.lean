module

public import Boltzmann.Molecule.Cutting.ToyCutMacro
public import Boltzmann.Molecule.Cutting.ToyCutStateTransition
public import Boltzmann.Molecule.Cutting.ToyCutInitialState

/-!
# Actual macro-first execution along original main actions

The original action list is executed on complete molecules. Each outer
cut uses the current original-atom correspondence. Its internal cuts act
only on its free macro, then execution resumes on the saved outer fixed
remainder. The returned final correspondence identifies the actual final
atoms with the original surviving carrier. This does not yet prove the
shape or goodness of every emitted molecule or the Model I filter counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A constructed actual output list and its final original-state map.
The certificates are produced by execution, not postulated as its input. -/
structure ToyCutMainResult (M : RawIncidence) (S : Finset M.Atom) where
  outputs : List MoleculeData
  remainder : MoleculeData
  outputsWellFormed : ∀ output ∈ outputs, output.WellFormed
  remainderWellFormed : remainder.WellFormed
  stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap remainder.incidence

/-- Execute original main actions with literal macro-first branching.
An empty macro is bookkeeping and leaves the actual molecule untouched. -/
def toyCutMainActions (M : RawIncidence) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (ops : List (ToyMainAction M)) :
    M.ToyCutMainResult (ops.foldl (fun T op => T \ op.atoms) S) :=
  match ops with
  | [] => ⟨[], data, by simp, hdata, stateMap⟩
  | op :: rest =>
    if hempty : op.atoms = ∅ then
      by
        simpa only [List.foldl_cons, hempty, Finset.sdiff_empty] using
          M.toyCutMainActions hC S data hdata stateMap rest
    else
      let A := M.toyCutStateSelection S stateMap op.atoms
      let innerCuts := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      let branch := data.toyCutMacroExecution hdata A innerCuts
      let branchWF := data.toyCutMacroExecution_wellFormed hdata A innerCuts
      let nextMap := M.toyCutStateTransition S stateMap hC hdata op.atoms
      let later := M.toyCutMainActions hC (S \ op.atoms) branch.2 branchWF.2 nextMap rest
      { outputs := branch.1 ++ later.outputs
        remainder := later.remainder
        outputsWellFormed := by
          intro output hm
          rcases List.mem_append.mp hm with hm | hm
          · exact branchWF.1 output hm
          · exact later.outputsWellFormed output hm
        remainderWellFormed := later.remainderWellFormed
        stateMap := later.stateMap }
termination_by ops.length

theorem toyCutMainResult_atomCount (M : RawIncidence) (S : Finset M.Atom)
    (result : M.ToyCutMainResult S) : result.remainder.incidence.atomCount = S.card := by
  have hc := Fintype.card_congr result.stateMap.atoms
  simpa only [Identity.card, toyFreePiece] using hc.symm

/-- The actual final state has no atoms when its original surviving set is
empty. This does not claim absence of empty edges or initial links. -/
theorem toyCutMainResult_atomCount_zero (M : RawIncidence)
    (result : M.ToyCutMainResult ∅) : result.remainder.incidence.atomCount = 0 := by
  simpa only [Finset.card_empty] using M.toyCutMainResult_atomCount ∅ result

/-- The original legal run determines exactly the remaining set used by
actual execution. No output count is inferred from this carrier identity. -/
theorem ToyMainRun.toyCut_remaining_fold {M : RawIncidence} {kind : ToyMainKind}
    {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin) :
    (steps.map Prod.snd).foldl (fun T op => T \ op.atoms) st.up.remaining =
      fin.up.remaining := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [← step.remaining_eq]
      exact ih

/-- Replay the chosen legal original run on actual complete molecules,
with a final map to its precise original terminal carrier. -/
def toyCutMainRun (M : RawIncidence) (hC : M.IsCMolecule)
    {kind : ToyMainKind} {U D X : Finset M.Atom} {st fin : ToyMainState M}
    {steps : List (ToyMainState M × ToyMainAction M)}
    (run : M.ToyMainRun kind U D X st steps fin)
    (data : MoleculeData) (hdata : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.up.remaining st.up.remaining).ToyCutIncidenceMap
      data.incidence) : M.ToyCutMainResult fin.up.remaining :=
  run.toyCut_remaining_fold ▸
    M.toyCutMainActions hC st.up.remaining data hdata stateMap (steps.map Prod.snd)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- Start actual macro-first execution at the original input molecule,
using the proved original-identity initial map. -/
noncomputable def toyCutInitialMainRun (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) {kind : RawIncidence.ToyMainKind}
    {U D X : Finset data.incidence.Atom} {fin : RawIncidence.ToyMainState data.incidence}
    {steps : List (RawIncidence.ToyMainState data.incidence ×
      RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyMainRun kind U D X data.incidence.toyMainInitial steps fin) :
    data.incidence.ToyCutMainResult fin.up.remaining :=
  data.incidence.toyCutMainRun hC run data hdata data.incidence.toyCutInitialStateMap

end Boltzmann.Molecule.MoleculeData
