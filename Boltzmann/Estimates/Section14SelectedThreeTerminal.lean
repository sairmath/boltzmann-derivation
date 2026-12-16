module

public import Boltzmann.Estimates.Prop1217ActualNativeFreeSingletonShapes
public import Boltzmann.Estimates.Prop1217ActualTerminalComponentShapes
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# The actual selected Three terminal is produced by its original piece

The original selected singleton supplies its whole actual free shape.
Its original atom determines an atom-bearing complete terminal component,
which retains that Three shape. This is the head case required to apply
the Section 14 Three gains to the same recorded tally; no native target
shape or nonempty-component premise is supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualComponentCarrierPartition ComponentRestrictionConstruction
noncomputable section

/-- Cutting an original singleton Three as free constructs its actual
atom-owning Three terminal, including the SAME original atom label. -/
theorem section14_selected_three_terminal
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (n : data.incidence.Atom) (shape : data.incidence.PieceIsThree Finset.univ {n})
    (fixed : CutTree (generalCutOutputData data wf {n} false)
      (generalCutOutputData_wellFormed data wf {n} false)) :
    let free := generalCutOutputData data wf {n} true
    let freeWf := generalCutOutputData_wellFormed data wf {n} true
    let tree := CutTree.cut {n} (.leaf free freeWf) fixed
    let terminal := terminalOfOriginalAtom tree n
    (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ ∧
      (terminalData tree terminal).incidence.IsRegular ∧
      ∀ atom : (terminalData tree terminal).incidence.Atom,
        terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ = n := by
  intro free freeWf tree terminal
  let atoms := generalCutOutputAtomEquiv data wf {n} true
  let selected := atoms.symm ⟨n, by simp⟩
  let located := (terminalAtomSigmaEquiv (.leaf free freeWf)).symm selected
  let component := located.1
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have read : terminalAtomSigmaEquiv tree ⟨Sum.inl component, located.2⟩ = n := by
    change (atoms (terminalAtomSigmaEquiv (.leaf free freeWf) located)).val = n
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (atoms.apply_symm_apply _)
  have current : terminal = Sum.inl component := by
    change terminalOfOriginalAtom tree n = Sum.inl component
    exact (congrArg (terminalOfOriginalAtom tree) read.symm).trans
      (terminalOfOriginalAtom_sigma tree (Sum.inl component) located.2)
  have freeShape := (q1217_actual_native_free_singleton_shapes data wf regular {n}).2.1 shape
  have freeRegular := generalCutOutputData_isRegular data wf {n} regular true
  have allAtoms := q1217_actual_component_allowed_all_atoms R (Or.inr (Or.inl freeShape)) ⟨located.2⟩
  have actualShape := (q1217_actual_component_all_atom_singleton_shapes R freeRegular allAtoms).2.1 freeShape
  rw [current]
  refine ⟨actualShape, isRegular_of_componentRestriction R freeRegular, ?_⟩
  intro atom
  change (atoms (terminalAtomSigmaEquiv (.leaf free freeWf) ⟨component, atom⟩)).val = n
  exact Finset.mem_singleton.mp (of_decide_eq_true (atoms _).property)

end
end Boltzmann.HardSphere
