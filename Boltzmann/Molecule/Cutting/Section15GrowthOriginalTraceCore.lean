module

public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionInitial
public import Boltzmann.Molecule.Cutting.Section15OptionOneChronologyOriginal

/-!
# Original records of the literal unsplit growth executor

Source: arXiv:2408.07818v3, Proposition 15.1 case (1), pages 185--186.
These records are extracted from the existing action list, with the actual
original survivor set before each action. The positionwise shape relation
uses the unchanged actual output list. No elementary shape, physical
goodness, positive degree, or final shape count is a construction premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Record the original before-state and actual selected atom carrier. -/
def section15GrowthOriginalRecords (M : RawIncidence) (S : Finset M.Atom) :
    List (ToyMainAction M) → List (Finset M.Atom × Finset M.Atom)
  | [] => []
  | op :: rest => (S, op.atoms) :: M.section15GrowthOriginalRecords (S \ op.atoms) rest

theorem Section15OptionOneOriginalTrace.append {S T U : Finset M.Atom}
    {first second : List (Finset M.Atom × Finset M.Atom)}
    (head : M.Section15OptionOneOriginalTrace S first T)
    (tail : M.Section15OptionOneOriginalTrace T second U) :
    M.Section15OptionOneOriginalTrace S (first ++ second) U := by
  induction head with
  | nil => exact tail
  | cons subset _ ih => exact .cons subset (ih tail)

theorem section15GrowthOriginalRecords_trace (M : RawIncidence)
    (S : Finset M.Atom) (ops : List (ToyMainAction M))
    (live : ∀ entry ∈ M.section15GrowthOriginalRecords S ops, entry.2 ⊆ entry.1) :
    M.Section15OptionOneOriginalTrace S (M.section15GrowthOriginalRecords S ops)
      (ops.foldl (fun T op => T \ op.atoms) S) := by
  induction ops generalizing S with
  | nil => exact .nil S
  | cons op rest ih =>
    exact .cons (live _ List.mem_cons_self)
      (ih _ (fun entry member => live entry (List.mem_cons_of_mem _ member)))

/-- An extraction from one particular actual execution, not a free choice
of output records. Constructors below generate the records from its cuts. -/
structure Section15GrowthOriginalExtraction (M : RawIncidence)
    (S T : Finset M.Atom) (outputs : List MoleculeData) where
  records : List (Finset M.Atom × Finset M.Atom)
  trace : M.Section15OptionOneOriginalTrace S records T
  shapes : List.Forall₂ (fun output entry =>
    M.Section15TransOutputShapes output entry.1 entry.2) outputs records

def Section15GrowthOriginalExtraction.append {S T U : Finset M.Atom}
    {first second : List MoleculeData}
    (head : M.Section15GrowthOriginalExtraction S T first)
    (tail : M.Section15GrowthOriginalExtraction T U second) :
    M.Section15GrowthOriginalExtraction S U (first ++ second) where
  records := head.records ++ tail.records
  trace := head.trace.append tail.trace
  shapes := List.rel_append head.shapes tail.shapes

/-- A survivor-index transport does not change any original record. -/
def section15GrowthOriginalTransport {S T U : Finset M.Atom}
    (equal : T = U) (actual : M.ToyCutMainResult T)
    (extraction : M.Section15GrowthOriginalExtraction S T actual.outputs) :
    M.Section15GrowthOriginalExtraction S U (equal ▸ actual).outputs := by
  subst U
  exact extraction

theorem section15GrowthOriginalRecords_output_shapes
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (ops : List (ToyMainAction M))
    (live : ∀ entry ∈ M.section15GrowthOriginalRecords S ops,
      entry.2 ⊆ entry.1 ∧ entry.2 ≠ ∅)
    (unsplit : ∀ op ∈ ops, op.refinement = [op.atoms])
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry => M.Section15TransOutputShapes output entry.1 entry.2)
      (M.toyCutMainActions allC S data wf stateMap ops).outputs
      (M.section15GrowthOriginalRecords S ops) := by
  induction ops generalizing S data with
  | nil =>
    simp only [toyCutMainActions, section15GrowthOriginalRecords]
    exact List.Forall₂.nil
  | cons op rest ih =>
    have valid := live (S, op.atoms) List.mem_cons_self
    have refinement := unsplit op List.mem_cons_self
    have localShape := M.section15Trans_actual_free_shapes S stateMap path allC wf
      op.atoms valid.1
    let selected := M.toyCutStateSelection S stateMap op.atoms
    let inner := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
    have later := ih (S \ op.atoms)
      (fun entry member => live entry (List.mem_cons_of_mem _ member))
      (fun next member => unsplit next (List.mem_cons_of_mem _ member))
      (data.toyCutMacroExecution wf selected inner).2
      (data.toyCutMacroExecution_wellFormed wf selected inner).2
      (M.toyCutStateTransition S stateMap allC wf op.atoms)
    have head : List.Forall₂
        (fun output entry => M.Section15TransOutputShapes output entry.1 entry.2)
        (data.toyCutMacroExecution wf selected inner).1 [(S, op.atoms)] := by
      simp only [inner, refinement, List.dropLast_singleton, List.map_nil,
        MoleculeData.toyCutMacroExecution_nil]
      exact List.Forall₂.cons localShape List.Forall₂.nil
    rw [toyCutMainActions, dite_eq_right valid.2]
    exact List.rel_append head later

/-- Extract literal records from an unsplit actual main-action replay. -/
def section15GrowthOriginalMain
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (ops : List (ToyMainAction M))
    (live : ∀ entry ∈ M.section15GrowthOriginalRecords S ops,
      entry.2 ⊆ entry.1 ∧ entry.2 ≠ ∅)
    (unsplit : ∀ op ∈ ops, op.refinement = [op.atoms])
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.Section15GrowthOriginalExtraction S (ops.foldl (fun T op => T \ op.atoms) S)
      (M.toyCutMainActions allC S data wf stateMap ops).outputs where
  records := M.section15GrowthOriginalRecords S ops
  trace := M.section15GrowthOriginalRecords_trace S ops (fun entry member => (live entry member).1)
  shapes := M.section15GrowthOriginalRecords_output_shapes path allC S ops live unsplit data wf stateMap

end
end Boltzmann.Molecule.RawIncidence
