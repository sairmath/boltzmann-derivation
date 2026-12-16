module

public import Boltzmann.Molecule.Section14CurrentFixedPortWitness
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputState
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors

/-!
# Original fixed witnesses for the actual surviving output

The fixed port selected in the standalone output has an original fixed
witness at the same surviving atom. Its phase agrees on original contact
support, even when an O serial pair reverses its fixed orientation. The
witness is chosen before the dimension, contact presentations and state.
This supplies the port variables needed by the Section 14 local gains.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutPhaseReader
open OvSegment.GeneralCutRegularContactSupport
open OvSegment.GeneralCutOriginalFactors
noncomputable section

/-- Every fixed port of the actual retained output, after later deletions,
has the SAME original fixed witness variable on regular-contact support. -/
theorem section14_actual_fixed_port_witness (data : MoleculeData)
    (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    let V := Finset.univ.filter (fun a => (atoms a).val ∉ D)
    ∀ p : F.incidence.Port,
      M.portAtom (ports p).val ∉ D →
      F.incidence.portForm V p = .nonemptyEnd .fixed →
      ∃ q : M.Port,
        M.portAtom q = M.portAtom (ports p).val ∧
        M.portForm (S \ D) q = .nonemptyEnd .fixed ∧
        M.SameMaximalOvSegment (M.portEdge (ports p).val) (M.portEdge q) ∧
        ∀ (d : ℕ) (presentations : M.Definition73AtomBranchPresentationFamily)
          (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M),
          (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
          (generalCutOutputState data wf Sᶜ false
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Sᶜ state)).1
              (F.incidence.portEdge p) = state.1 (M.portEdge q) := by
  intro M F atoms ports V p survives fixed
  have retainedAtom (a : F.incidence.Atom) : (atoms a).val ∈ S := by
    simpa using (atoms a).property
  have retained : M.portAtom (ports p).val ∈ S := by
    simpa using (ports p).property
  have stateEq : V = Finset.univ.filter (fun a => (atoms a).val ∈ S \ D) := by
    ext a
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun h => ⟨retainedAtom a, h⟩, And.right⟩
  have native := p1218_actual_output_state_portForm data wf Sᶜ (S \ D) false p
  rw [← stateEq] at native
  have sourceFixed := native.symm.trans fixed
  obtain ⟨q, owner, form, segment⟩ :=
    (section14_currentCut_fixed_port_correspondence wf.linePathWellFormed
      wf.parentAcyclic regular S D (ports p).val
      (Finset.mem_sdiff.mpr ⟨retained, survives⟩)).1 sourceFixed
  refine ⟨q, owner, form, segment, ?_⟩
  intro d presentations epsilon state contacts
  let R := generalCutOutputRealization data wf Sᶜ false
  have edge : R.edgeEquiv.symm (F.incidence.portEdge p) = (R.portEquiv.symm p).edge := by
    apply R.edgeEquiv.injective
    rw [← R.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have phase : (generalCutOutputState data wf Sᶜ false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Sᶜ state)).1
        (F.incidence.portEdge p) = state.1 (M.portEdge (ports p).val) := by
    change generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic Sᶜ d state.1
      (R.edgeEquiv.symm (F.incidence.portEdge p)).val = _
    rw [edge]
    exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic Sᶜ d state.1
      (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed Sᶜ d
        presentations epsilon state contacts) (ports p).val
  exact phase.trans (wf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations epsilon state contacts segment)

end
end Boltzmann.Molecule.RawIncidence
