module

public import Boltzmann.Molecule.Cutting.ToyMainCount
public import Boltzmann.Molecule.Cutting.ToyCutOperation
public import Mathlib.Data.List.Forall2

/-!
# Output counts from pointwise correspondence to the original records

The same ordered actual outputs and original entries are related one by
one before their filtered lengths are compared. This does not construct
an output equivalence from cardinality or recover pointwise facts from a
sum. It also does not identify an output count with a full component count
without the separate component-uniqueness argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Pointwise predicate equivalence along the same two ordered lists
transfers the actual output count to the existing original `toyUpCount`. -/
theorem toyCutOutput_count_eq (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop) (Q : MoleculeData → Prop)
    {outputs : List MoleculeData} {entries : List (UpState M × Finset M.Atom)}
    (paired : List.Forall₂
      (fun output entry => Q output ↔ P entry.1.remaining entry.2) outputs entries) :
    (outputs.filter fun output => decide (Q output)).length = M.toyUpCount P entries := by
  classical
  have filtered := List.rel_filter
    (p := fun output : MoleculeData => decide (Q output))
    (q := fun entry : UpState M × Finset M.Atom => decide (P entry.1.remaining entry.2))
    (R := fun output entry => Q output ↔ P entry.1.remaining entry.2)
    (by intro output entry h; simpa only [decide_eq_true_eq] using h) paired
  exact filtered.length_eq

end Boltzmann.Molecule.RawIncidence
