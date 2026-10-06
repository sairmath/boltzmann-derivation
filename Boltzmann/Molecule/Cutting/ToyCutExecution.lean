module

public import Boltzmann.Molecule.Cutting.ToyCutOperationCarriers

/-!
# Executing ordered cuts on complete actual remainders

At every stage the emitted free molecule is retained, and the remaining
original cut sets are pulled back to the actual fixed output's atom carrier.
Recursion terminates by the literal length of the supplied cut list. No
line-path or output-molecule certificate is assumed at any stage.

This file constructs the actual execution and its complete well-formed
outputs. Shape and goodness comparisons with the original Toy records are
separate obligations; list-length conservation alone does not prove them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Execute the cuts in their given order, retaining each free output and
returning the final actual fixed remainder separately. -/
def toyCutExecution (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) : List MoleculeData × MoleculeData :=
  match pieces with
  | [] => ([], data)
  | A :: rest =>
      let remaining := data.toyCutOutput hdata A false
      let later := remaining.toyCutExecution (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A))
      (data.toyCutOutput hdata A true :: later.1, later.2)
termination_by pieces.length
decreasing_by simp

/-- Every emitted molecule and the final actual remainder are well formed. -/
theorem toyCutExecution_wellFormed (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) :
    (∀ output ∈ (data.toyCutExecution hdata pieces).1, output.WellFormed) ∧
      (data.toyCutExecution hdata pieces).2.WellFormed := by
  cases pieces with
  | nil => simpa only [toyCutExecution, List.not_mem_nil, false_implies,
      implies_true, true_and] using hdata
  | cons A rest =>
      have ih := (data.toyCutOutput hdata A false).toyCutExecution_wellFormed
        (data.toyCutOutput_wellFormed hdata A false)
        (rest.map (data.toyCutRemainingSelection hdata A))
      rw [toyCutExecution]
      refine ⟨?_, ih.2⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · exact data.toyCutOutput_wellFormed hdata A true
      · exact ih.1 output member
termination_by pieces.length
decreasing_by simp

/-- There is one actual emitted output per supplied cut position, in the
same order; this assertion makes no claim about its elementary shape. -/
theorem toyCutExecution_length (data : MoleculeData) (hdata : data.WellFormed)
    (pieces : List (Finset data.incidence.Atom)) :
    (data.toyCutExecution hdata pieces).1.length = pieces.length := by
  cases pieces with
  | nil => simp only [toyCutExecution, List.length_nil]
  | cons A rest =>
      rw [toyCutExecution, List.length_cons,
        toyCutExecution_length, List.length_map, List.length_cons]
termination_by pieces.length
decreasing_by simp

/-- The two-cut executor is precisely the already constructed
residual-only two-step operation, including its retained first free value. -/
theorem toyCutExecution_two (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) :
    data.toyCutExecution hdata [A, B] =
      ([data.toyCutOutput hdata A true, data.toyCutSecondOutput hdata A B true],
        data.toyCutSecondOutput hdata A B false) := by
  simp only [toyCutExecution, List.map_cons, List.map_nil]

end
end Boltzmann.Molecule.MoleculeData
