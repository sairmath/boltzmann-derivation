module

public import Boltzmann.Molecule.Cutting.ToyCutOutputGraph
public import Boltzmann.Molecule.Cutting.ToyCutSecondConditions
public import Boltzmann.Molecule.Cutting.ToyWholeAtomComponents

/-!
# Complete components of the actual second free output

The first fixed remainder contains no empty edges, so neither second output
has an atom-free edge component. Composing the actual whole-component map
with the explicit two-cut graph map identifies the second free output's
complete components with the original induced atom components. This is the
carrier used for the strict upper outside piece in Remark 11.25(1).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Every complete second-free component is identified through a real
incident atom and its composed original decoder, for disjoint selections. -/
def toyCutSecondFree_moleculeComponentEquiv (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.MoleculeComponent ≃
      data.incidence.BondComponent B :=
  ((data.toyCutSecondOutput hdata A B true).toyWholeAtomComponentEquiv
    (data.toyCutSecondOutput_wellFormed hdata A B true)
    (data.toyCutSecondOutput_emptyEndEdges hdata A B true)).symm.trans
      (data.toyCutSecondFree_bondComponentEquiv hdata A B hdis)

/-- The complete-component correspondence retains the original identity
of every incident atom, not merely the number of components. -/
theorem toyCutSecondFree_moleculeComponentEquiv_atom (data : MoleculeData)
    (hdata : data.WellFormed) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B)
    (a : (data.toyCutSecondOutput hdata A B true).incidence.AtomIn Finset.univ) :
    data.toyCutSecondFree_moleculeComponentEquiv hdata A B hdis
      ((data.toyCutSecondOutput hdata A B true).incidence.moleculeComponentOfAtom
        (data.toyCutSecondOutput_wellFormed hdata A B true).atomsHaveTwoBottomPorts a.val) =
      data.incidence.atomBondComponent B
        (data.toyCutSecondFree_graphAtoms hdata A B hdis a) := by
  let output := data.toyCutSecondOutput hdata A B true
  let hw := data.toyCutSecondOutput_wellFormed hdata A B true
  let he := data.toyCutSecondOutput_emptyEndEdges hdata A B true
  rw [← output.toyWholeAtomComponentEquiv_atom hw he a]
  change data.toyCutSecondFree_bondComponentEquiv hdata A B hdis
    ((output.toyWholeAtomComponentEquiv hw he).symm
      (output.toyWholeAtomComponentEquiv hw he
        (output.incidence.atomBondComponent Finset.univ a))) = _
  rw [Equiv.symm_apply_apply]
  exact data.toyCutSecondFree_bondComponentEquiv_atom hdata A B hdis a

/-- The complete second-free component count is the original second
selection's component number, derived from the named component map. -/
theorem toyCutSecondFree_moleculeComponent_card (data : MoleculeData)
    (hdata : data.WellFormed) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    Nat.card (data.toyCutSecondOutput hdata A B true).incidence.MoleculeComponent =
      data.incidence.bondComponentNumber B := by
  classical
  rw [RawIncidence.bondComponentNumber, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (data.toyCutSecondFree_moleculeComponentEquiv hdata A B hdis)

end
end Boltzmann.Molecule.MoleculeData
