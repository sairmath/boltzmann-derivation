module

public import Boltzmann.Estimates.Section92ActualOBornEmptyEnds

/-!
# Section 15 exports: a word that deletes nothing has no O-born empty end

Locked arXiv:2408.07818v3: Definition 8.10 and Definition 3.10(1) (deletions
before cuts; deleting an O-atom); proof of Proposition 6.3 assuming
Proposition 15.1 (printed p. 178: the DOWN sequence only cuts).

The Section 9.2 per-leaf input needs `NoOBornEmptyEndCore`: no deletion prefix
of the word splices an empty end. A word whose every deletion prefix has no
step has none to splice. The DOWN word of the Section 15 tree is such a word:
its single original branch keeps the source and its deletion prefix is
`ODeletionPrefix.done`. The class-level removal `M → M°` happens before the
word and is not one of its deletions.

* `traces_of_stepCount_eq_zero` and `traces_of_done`: the trace conjunct
  `∀ β, (word.trace β).SplicesNoEmptyEnd` for a word whose prefixes have no
  step, or are `done` on the source up to the equality of the targets.
* `noOBornEmptyEndCore_of_stepCount_eq_zero` and `noOBornEmptyEndCore_of_done`:
  the per-leaf hypothesis `NoOBornEmptyEndCore` of any per-leaf core whose
  word is such a word.

Nonclaims: no word is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15Export

open Boltzmann.Molecule Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section92ActualOBornEmptyEnds

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **A word whose deletion prefixes have no step splices no empty end.** -/
theorem traces_of_stepCount_eq_zero (word : Word source d)
    (zero : ∀ β, (word.trace β).stepCount = 0) : ∀ β, (word.trace β).SplicesNoEmptyEnd :=
  fun β => (word.trace β).splicesNoEmptyEnd_of_stepCount_eq_zero (zero β)

/-- **A word whose deletion prefixes are the identity `done` on the source
splices no empty end**, with the target of each branch equal to the source
data up to an equality (read through `HEq`). -/
theorem traces_of_done (word : Word source d)
    (identity : ∀ β, ∃ _ : word.target β = source.molecule.data,
      HEq (word.trace β) (ODeletionPrefix.done source.molecule.data source.molecule.wellFormed)) :
    ∀ β, (word.trace β).SplicesNoEmptyEnd := by
  intro β
  obtain ⟨same, identical⟩ := identity β
  revert identical
  generalize word.trace β = trace
  revert trace
  rw [same]
  intro trace identical
  rw [eq_of_heq identical]
  exact ODeletionPrefix.splicesNoEmptyEnd_done _ _

/-- **No O-born empty end for a per-leaf core whose word deletes nothing**
(deletion prefixes without a step). -/
theorem noOBornEmptyEndCore_of_stepCount_eq_zero (output : PerLeafCore constants input)
    (zero : ∀ β, (output.word.trace β).stepCount = 0) : NoOBornEmptyEndCore output :=
  noOBornEmptyEndCore_of_traces output (traces_of_stepCount_eq_zero output.word zero)

/-- **No O-born empty end for a per-leaf core whose deletion prefixes are
`done` on the source.** -/
theorem noOBornEmptyEndCore_of_done (output : PerLeafCore constants input)
    (identity : ∀ β, ∃ _ : output.word.target β = source.molecule.data,
      HEq (output.word.trace β)
        (ODeletionPrefix.done source.molecule.data source.molecule.wellFormed)) :
    NoOBornEmptyEndCore output :=
  noOBornEmptyEndCore_of_traces output (traces_of_done output.word identity)

end Boltzmann.Estimates.Section15Export
