module

public import Boltzmann.Estimates.Section14ActualFreeTerminalGoodPair
public import Boltzmann.Molecule.ActualTerminalAtomPartition

/-!
# The original selected good pair owns its actual 33A terminal

An original atom of the selected pair locates its actual atom-bearing
complete component. Existing connectivity retains the whole actual pair.
Original goodness then reaches this SAME terminal on the exact image
support, with no native shape or nonempty-component hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualComponentCarrierPartition ComponentRestrictionConstruction
noncomputable section

/-- The selected original pair constructs its actual 33A terminal before
any support is chosen; original contact-supported goodness is inherited. -/
theorem section14_selected_pair_terminal
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) (shape : data.incidence.PieceIsThirtyThreeA Finset.univ A)
    (a : data.incidence.Atom) (member : a ∈ A)
    (fixed : CutTree (generalCutOutputData data wf A false)
      (generalCutOutputData_wellFormed data wf A false)) :
    let free := generalCutOutputData data wf A true
    let freeWf := generalCutOutputData_wellFormed data wf A true
    let tree := CutTree.cut A (.leaf free freeWf) fixed
    let terminal := terminalOfOriginalAtom tree a
    (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∧ (terminalData tree terminal).incidence.IsRegular ∧
      (∀ atom : (terminalData tree terminal).incidence.Atom, terminalAtomSigmaEquiv tree ⟨terminal, atom⟩ ∈ A) ∧
      ∀ (d : ℕ) (epsilon : ℝ) (original : data.incidence.Definition73AtomBranchPresentationFamily)
        (support : Set (Definition94Variables d data.incidence)),
        (∀ state ∈ support, ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) →
        (GoodnessContext.mk epsilon support data.links data.layers).IsGoodThirtyThreeA
          ((CutComponent.remainderOf data.incidence Finset.univ).piece A) →
        let read := fun state : Definition94Variables d data.incidence =>
          terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
            (definition73RestrictStarPhase d data.incidence state.1, state.2) terminal
        (GoodnessContext.mk epsilon (read '' support) (terminalData tree terminal).links (terminalData tree terminal).layers).IsGoodThirtyThreeA
          ((CutComponent.remainderOf (terminalData tree terminal).incidence Finset.univ).piece Finset.univ) := by
  intro free freeWf tree terminal
  let atoms := generalCutOutputAtomEquiv data wf A true
  let selected := atoms.symm ⟨a, decide_eq_true member⟩
  let located := (terminalAtomSigmaEquiv (.leaf free freeWf)).symm selected
  let component := located.1
  let R := canonicalComponentRestrictionRealization freeWf {component}
  have read : terminalAtomSigmaEquiv tree ⟨Sum.inl component, located.2⟩ = a := by
    change (atoms (terminalAtomSigmaEquiv (.leaf free freeWf) located)).val = a
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (atoms.apply_symm_apply _)
  have current : terminal = Sum.inl component :=
    (congrArg (terminalOfOriginalAtom tree) read.symm).trans
      (terminalOfOriginalAtom_sigma tree (Sum.inl component) located.2)
  have freeShape := q1217_actual_native_free_thirtyThreeA data wf regular A shape
  have freeRegular := generalCutOutputData_isRegular data wf A regular true
  have allAtoms := q1217_actual_component_allowed_all_atoms R
    (Or.inr (Or.inr (Or.inr freeShape))) ⟨located.2⟩
  have actualShape := q1217_actual_component_thirtyThreeA R freeRegular allAtoms freeShape
  rw [current]
  refine ⟨actualShape, isRegular_of_componentRestriction R freeRegular, ?_, ?_⟩
  · intro atom
    change (atoms (terminalAtomSigmaEquiv (.leaf free freeWf) ⟨component, atom⟩)).val ∈ A
    exact of_decide_eq_true (atoms _).property
  · intro d epsilon original support contacts good
    exact section14_actual_free_terminal_good_thirtyThreeA data wf regular A fixed component
      epsilon original support contacts ⟨located.2⟩ good

end
end Boltzmann.HardSphere
