module

public import Boltzmann.Molecule.Cutting.ToyCutInitialState
public import Boltzmann.Molecule.Cutting.ToyCutStateTransition

/-!
# Original selections at the actual initial state

The existing initial atom map selects exactly the supplied original atom
set. This identity specializes the public free and fixed state maps to a
literal first cut, without replacing their incidence maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Selecting through the original initial map is the literal original set. -/
@[simp] theorem toyCutInitialStateSelection_eq (data : MoleculeData)
    (A : Finset data.incidence.Atom) :
    data.incidence.toyCutStateSelection (data := data) Finset.univ
      data.incidence.toyCutInitialStateMap A = A := by
  let M := data.incidence
  classical
  ext a
  rw [M.mem_toyCutStateSelection]
  have h : (M.toyFreeAtomEquiv Finset.univ
      (M.toyCutInitialStateMap.atoms.symm a)).val = a :=
    M.toyCutInitialStateMap.atoms.apply_symm_apply a
  rw [h]

end
end Boltzmann.Molecule.MoleculeData
