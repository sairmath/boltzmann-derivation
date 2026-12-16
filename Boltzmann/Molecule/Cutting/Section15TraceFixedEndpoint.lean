module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceCore

/-!
# Exact saved fixed endpoint of original cut records

Source: Definition 8.16, Lemma 12.6 and Proposition 15.1. Literal outer
fixed cuts determine the final complete molecule AND its original reader.
Internal refinement of a free branch does not enter this recursion. The
comparison with actual main actions retains the complete dependent reader
pair and filters only genuine empty bookkeeping actions. This is an
identity of actual endpoints, not merely equality of remaining atom sets.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

/-- The original reader at the endpoint of literal outer fixed cuts.
Internal refinements of each free branch never enter this recursion. -/
def section15TraceFixedEndpoint (M : RawIncidence) (layers : LayerData M) (d : ℕ)
    (allC : M.IsCMolecule) (S : Finset M.Atom)
    (records : List (Finset M.Atom × Finset M.Atom))
    (current : MoleculeData) (wf : current.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : M.Section15MaintrWeakReader layers d S current stateMap) : ToyCutReadOutput M d :=
  match records with
  | [] => ⟨current, reader.read⟩
  | (_, A) :: rest =>
      M.section15TraceFixedEndpoint layers d allC (S \ A) rest
        (current.toyCutOutput wf (M.toyCutStateSelection S stateMap A) false)
        (current.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) false)
        (M.toyCutStateTransition S stateMap allC wf A) (reader.fixed allC wf A)

/-- Original record annotations do not replace or alter the actual cuts.
Equal ordered cut carriers give the identical saved dependent reader pair. -/
theorem section15TraceFixedEndpoint_eq_of_cuts (M : RawIncidence)
    (layers : LayerData M) (d : ℕ) (allC : M.IsCMolecule)
    (S : Finset M.Atom)
    (first second : List (Finset M.Atom × Finset M.Atom))
    (cuts : first.map Prod.snd = second.map Prod.snd)
    (current : MoleculeData) (wf : current.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : M.Section15MaintrWeakReader layers d S current stateMap) :
    M.section15TraceFixedEndpoint layers d allC S first current wf stateMap reader =
      M.section15TraceFixedEndpoint layers d allC S second current wf stateMap reader := by
  induction first generalizing S second current with
  | nil =>
    have empty : second = [] := List.map_eq_nil_iff.mp cuts.symm
    subst second
    rfl
  | cons entry rest ih =>
    cases second with
    | nil => simp at cuts
    | cons next tail =>
      have equal := List.cons.inj cuts
      obtain ⟨before, A⟩ := entry
      obtain ⟨other, B⟩ := next
      have same : A = B := equal.1
      subst B
      exact ih (S \ A) tail equal.2
        (current.toyCutOutput wf (M.toyCutStateSelection S stateMap A) false)
        (current.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap A) false)
        (M.toyCutStateTransition S stateMap allC wf A) (reader.fixed allC wf A)

/-- The exact reader pair agrees with the existing actual main-action
replay. Nonempty actions may have arbitrary genuine inner refinements. -/
theorem section15TraceFixedEndpoint_eq_mainReaders (M : RawIncidence)
    (layers : LayerData M) (d : ℕ) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (ops : List (ToyMainAction M))
    (current : MoleculeData) (wf : current.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap current.incidence)
    (reader : M.Section15MaintrWeakReader layers d S current stateMap) :
    M.section15TraceFixedEndpoint layers d allC S
        (M.section15GrowthOriginalRecords S (ops.filter fun op => decide (op.atoms ≠ ∅)))
        current wf stateMap reader =
      (M.toyCutMainActionsReaders allC S current wf stateMap ops M d reader.read).2 := by
  induction ops generalizing S current with
  | nil => simp only [List.filter_nil, section15GrowthOriginalRecords,
      section15TraceFixedEndpoint, toyCutMainActionsReaders]
  | cons op rest ih =>
    by_cases empty : op.atoms = ∅
    · simp only [List.filter_cons, empty, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ite_false, toyCutMainActionsReaders]
      exact ih S current wf stateMap reader
    · simp only [List.filter_cons, decide_eq_true empty, ite_true,
        section15GrowthOriginalRecords, section15TraceFixedEndpoint,
        toyCutMainActionsReaders, ite_eq_right empty]
      exact ih (S \ op.atoms)
        (current.toyCutOutput wf (M.toyCutStateSelection S stateMap op.atoms) false)
        (current.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap op.atoms) false)
        (M.toyCutStateTransition S stateMap allC wf op.atoms) (reader.fixed allC wf op.atoms)

end
end Boltzmann.Molecule.RawIncidence
