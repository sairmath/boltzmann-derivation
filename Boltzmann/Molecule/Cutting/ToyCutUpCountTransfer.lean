module

public import Boltzmann.Molecule.Cutting.ToyCutOutputCountTransfer
public import Boltzmann.Molecule.Cutting.ToyThreeCompTrace

/-!
# Actual output counts after omitting empty cut records

The actual output list is related pointwise to the nonempty original entries.
If the original predicate is false on empty cuts, omitting those records does
not change its existing `toyUpCount`. No shape or count fact is recovered from
cardinality, and the original order of all nonempty entries is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- A pointwise correspondence to the nonempty records transfers the actual
filtered count to the original full record list, when empty cuts never count. -/
theorem toyCutOutput_count_eq_of_nonempty_entries (M : RawIncidence)
    (P : Finset M.Atom → Finset M.Atom → Prop) (Q : MoleculeData → Prop)
    (hPempty : ∀ S, ¬ P S ∅)
    {outputs : List MoleculeData} {steps : List (UpState M × Finset M.Atom)}
    (paired : List.Forall₂
      (fun output entry => Q output ↔ P entry.1.remaining entry.2) outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅))) :
    (outputs.filter fun output => decide (Q output)).length = M.toyUpCount P steps := by
  have count := M.toyCutOutput_count_eq P Q paired
  apply count.trans
  have hP : ∀ S A, P S A → A.Nonempty := by
    intro S A hp
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hPempty S (he ▸ hp)
  apply M.toyUpCount_eq_of_nonempty_observations P hP
  simp only [List.filter_map, List.filter_filter, Finset.nonempty_iff_ne_empty,
    Function.comp_def, Bool.and_self]

end Boltzmann.Molecule.RawIncidence
