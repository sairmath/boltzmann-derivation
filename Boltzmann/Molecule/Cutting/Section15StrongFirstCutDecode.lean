module

public import Boltzmann.Molecule.Cutting.Section15StrongFixedMaps
public import Boltzmann.Molecule.Cutting.ToyCutInitialFreeMap

/-!
# Original atom identities in the same first-free-output map

The public first-free incidence map already proves universal original
phase/time reader identities. Evaluating its time identity at a separating
real-valued coordinate function recovers the literal native atom decoder.
This is an identity of finite original carriers, not an assumption about
physical support or a cardinality-selected bijection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

theorem section15StrongFirstCut_atom_decode (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (A : Finset data.incidence.Atom)
    (p : (data.incidence.toyFreePiece A).Port) :
    (data.toyCutOutputAtoms wf A true
      ((data.toyCutOutput wf A true).incidence.portAtom
        ((data.toyCutInitialFreeMap wf allC A).ports p))).val =
      data.incidence.portAtom (data.incidence.toyFreePortEquiv A p).val := by
  let first := (data.toyCutOutputAtoms wf A true
    ((data.toyCutOutput wf A true).incidence.portAtom
      ((data.toyCutInitialFreeMap wf allC A).ports p))).val
  let second := data.incidence.portAtom (data.incidence.toyFreePortEquiv A p).val
  by_contra different
  have unequal : second ≠ first := Ne.symm different
  let z : Definition73AllEdgeRealAssociatedVariables 0 data.incidence :=
    ⟨fun _ => ⟨0, 0⟩, fun atom => if atom = first then 1 else 0⟩
  have same := (data.toyCutInitialFreeMap_reader_port wf allC A 0 p z).2
  change (if first = first then (1 : ℝ) else 0) = (if second = first then 1 else 0) at same
  simp only [ite_eq_right unequal] at same
  norm_num at same

end
end Boltzmann.Molecule.MoleculeData
