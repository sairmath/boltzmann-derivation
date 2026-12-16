module

public import Boltzmann.Molecule.Section14TerminalPortLift
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms

/-!
# The selected free terminal retains the external-port exclusion

A complete free-output component's fixed port reads back to a fixed port
of the original whole state. The same literal port decoder and seriality
reflection therefore preserve the exclusion needed by the Section 14
external near-position gain. The fixed continuation is left arbitrary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalWitnessReadback
open Classical RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualThreeOriginalAtomReadback MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction
noncomputable section

/-- The actual free terminal's literal port retains the original exclusion
from its fixed port and, at O atoms, the fixed serial pair. -/
theorem free_terminal_external_port
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (fixed : CutTree (generalCutOutputData data wf A false)
      (generalCutOutputData_wellFormed data wf A false)) :
    let F := generalCutOutputData data wf A true
    let wfF := generalCutOutputData_wellFormed data wf A true
    let free := CutTree.leaf F wfF
    let tree := CutTree.cut A free fixed
    ∀ (component : TerminalComponent free)
      (q : (terminalData tree (Sum.inl component)).incidence.Port),
      data.incidence.portForm Finset.univ (originalPort tree (Sum.inl component) q) ≠ .nonemptyEnd .fixed →
      (∀ f : data.incidence.Port,
        data.incidence.portAtom f = data.incidence.portAtom (originalPort tree (Sum.inl component) q) →
        data.incidence.portForm Finset.univ f = .nonemptyEnd .fixed →
        data.incidence.atomKind (data.incidence.portAtom (originalPort tree (Sum.inl component) q)) = .O →
          ¬ data.incidence.SerialPortsAt (originalPort tree (Sum.inl component) q) f) →
      let N := (terminalData tree (Sum.inl component)).incidence
      N.portForm Finset.univ q ≠ .nonemptyEnd .fixed ∧
      ∀ p : N.Port, N.portAtom p = N.portAtom q →
        N.portForm Finset.univ p = .nonemptyEnd .fixed →
        N.atomKind (N.portAtom q) = .O → ¬ N.SerialPortsAt q p := by
  intro F wfF free tree component q originalFree originalNonserial N
  let R := canonicalComponentRestrictionRealization wfF {component}
  have originalFixed (p : N.Port) (form : N.portForm Finset.univ p = .nonemptyEnd .fixed) :
      data.incidence.portForm Finset.univ (originalPort tree (Sum.inl component) p) = .nonemptyEnd .fixed := by
    have edge := R.portEdge_map (R.portEquiv.symm p)
    have formMap := (congrArg
      (componentRestrictionData F wfF {component}).incidence.edgeForm edge).trans
        (R.edgeForm_map (R.portEquiv.symm p).edge)
    simp only [Equiv.apply_symm_apply] at formMap
    have nativeForm : N.edgeForm (N.portEdge p) = .nonemptyEnd .fixed :=
      (N.portForm_univ p).symm.trans form
    have kept : F.incidence.portForm Finset.univ (R.portEquiv.symm p).val = .nonemptyEnd .fixed :=
      (F.incidence.portForm_univ _).trans (formMap.symm.trans nativeForm)
    have law := p1218_actual_free_output_fixed_sdiff_iff data wf A ∅ (Finset.empty_subset _)
      (R.portEquiv.symm p).val
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
    exact law.mp kept
  refine ⟨fun form => originalFree (originalFixed q form), ?_⟩
  intro p same fixedPort isO serial
  have sameOriginal : data.incidence.portAtom (originalPort tree (Sum.inl component) p) =
      data.incidence.portAtom (originalPort tree (Sum.inl component) q) := by
    rw [originalPort_atom, originalPort_atom]
    exact congrArg (fun a => terminalAtomSigmaEquiv tree ⟨Sum.inl component, a⟩) same
  have originalO : data.incidence.atomKind
      (data.incidence.portAtom (originalPort tree (Sum.inl component) q)) = .O := by
    rw [originalPort_atom, terminalAtomSigmaEquiv_kind]
    exact isO
  exact originalNonserial _ sameOriginal (originalFixed p fixedPort) originalO
    (terminal_serial_reflect tree (Sum.inl component) q p serial)

end
end Boltzmann.Molecule.Section14TerminalWitnessReadback
