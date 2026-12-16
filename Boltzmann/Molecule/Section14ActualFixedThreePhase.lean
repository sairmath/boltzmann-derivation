module

public import Boltzmann.Molecule.Section14ActualFixedPortWitness

/-!
# The prescribed degree-three fixed variable survives the actual cut

A degree-three atom has one original fixed port. Thus the actual output's
fixed witness from Section14ActualFixedPortWitness must be the original
port used in Definition 9.4. This discharges the variable identification
needed by the Section 14 good 33A separation clauses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open OvSegment.GeneralCutOriginalFactors
noncomputable section

/-- The actual fixed phase equals the prescribed original fixed-port phase
at a surviving degree-three atom, for every original contact state. -/
theorem section14_actual_degree_three_fixed_phase (data : MoleculeData)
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
      ∀ q : M.Port, M.portAtom q = M.portAtom (ports p).val →
      M.portForm (S \ D) q = .nonemptyEnd .fixed →
      M.degreeIn (S \ D) (M.portAtom q) = 3 →
      ∀ (d : ℕ) (presentations : M.Definition73AtomBranchPresentationFamily)
        (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M),
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        (generalCutOutputState data wf Sᶜ false
          (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic Sᶜ state)).1
            (F.incidence.portEdge p) = state.1 (M.portEdge q) := by
  intro M F atoms ports V p survives fixed q owner originalFixed degree
  obtain ⟨r, rOwner, rFixed, _, phase⟩ :=
    section14_actual_fixed_port_witness data wf regular S D p survives fixed
  have count := M.degreeIn_add_card_fixedPortsIn wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts (S \ D) (M.portAtom q)
  have one : (M.fixedPortsIn (S \ D) (M.portAtom q)).card ≤ 1 := by omega
  have memberR : r ∈ M.fixedPortsIn (S \ D) (M.portAtom q) :=
    (M.mem_fixedPortsIn _ _ _).mpr ⟨rOwner.trans owner.symm, rFixed⟩
  have memberQ : q ∈ M.fixedPortsIn (S \ D) (M.portAtom q) :=
    (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, originalFixed⟩
  have same : r = q := Finset.card_le_one.mp one r memberR q memberQ
  subst r
  exact phase

end
end Boltzmann.Molecule.RawIncidence
