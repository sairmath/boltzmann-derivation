module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1218CurrentCutLaterState

/-!
# Original later states on the same second standalone free output

First cut the complement of the original retained state, then select a
part on that actual standalone fixed output. Every later deletion on the
resulting standalone free molecule has the original surviving degree and
C-fixed status. Both decoders remain the literal actual-output decoders.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Degrees after further deletions in the same second actual standalone
output equal the original current-state degrees after those deletions. -/
theorem p1218_stageFour_second_free_degree_sdiff
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    ∀ a : G.incidence.Atom, (atomsF (atomsG a).val).val ∉ D →
      G.incidence.degreeIn
          (Finset.univ.filter (fun b => (atomsF (atomsG b).val).val ∉ D)) a =
        M.degreeIn (S \ D) (atomsF (atomsG a).val).val := by
  classical
  intro M F wfF atomsF T G atomsG a survives
  let removed := Finset.univ.filter (fun b : F.incidence.Atom => (atomsF b).val ∈ D)
  have selected : removed ⊆ T := by
    intro b member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside (Finset.mem_filter.mp member).2⟩
  have secondState :
      (Finset.univ.filter (fun b : G.incidence.Atom => (atomsF (atomsG b).val).val ∉ D)) =
        Finset.univ.filter (fun b => (atomsG b).val ∉ removed) := by
    ext b
    simp only [removed, Finset.mem_filter, Finset.mem_univ, true_and]
  have firstState : (Finset.univ \ removed : Finset F.incidence.Atom) =
      Finset.univ.filter (fun b => (atomsF b).val ∈ S \ D) := by
    ext b
    have retained : (atomsF b).val ∈ S := by simpa using (atomsF b).property
    simp only [removed, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff,
      retained, true_and]
  rw [secondState, p1218_actual_free_output_degree_sdiff F wfF T removed selected,
    firstState, p1218_actual_output_state_degree data wf Sᶜ (S \ D) false]
  exact p1218_currentCut_degree_sdiff wf.linePathWellFormed wf.parentAcyclic regular S D
    (Finset.mem_sdiff.mpr ⟨by simpa using (atomsF (atomsG a).val).property, survives⟩)

/-- C-fixed status after further deletions is the original later C-fixed
status at the literal twice-decoded port of the same actual output. -/
theorem p1218_stageFour_second_free_cPort_fixed_sdiff_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (S A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let portsF := generalCutOutputPortEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let portsG := generalCutOutputPortEquiv F wfF T true
    ∀ p : G.incidence.Port,
      M.portAtom (portsF (portsG p).val).val ∉ D →
      M.atomKind (M.portAtom (portsF (portsG p).val).val) = .C →
      (G.incidence.portForm
          (Finset.univ.filter (fun b => (atomsF (atomsG b).val).val ∉ D)) p =
            .nonemptyEnd .fixed ↔
        M.portForm (S \ D) (portsF (portsG p).val).val = .nonemptyEnd .fixed) := by
  classical
  intro M F wfF atomsF portsF T G atomsG portsG p survives hC
  let removed := Finset.univ.filter (fun b : F.incidence.Atom => (atomsF b).val ∈ D)
  have selected : removed ⊆ T := by
    intro b member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inside (Finset.mem_filter.mp member).2⟩
  have secondState :
      (Finset.univ.filter (fun b : G.incidence.Atom => (atomsF (atomsG b).val).val ∉ D)) =
        Finset.univ.filter (fun b => (atomsG b).val ∉ removed) := by
    ext b
    simp only [removed, Finset.mem_filter, Finset.mem_univ, true_and]
  have firstState : (Finset.univ \ removed : Finset F.incidence.Atom) =
      Finset.univ.filter (fun b => (atomsF b).val ∈ S \ D) := by
    ext b
    have retained : (atomsF b).val ∈ S := by simpa using (atomsF b).property
    simp only [removed, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff,
      retained, true_and]
  rw [secondState, p1218_actual_free_output_fixed_sdiff_iff F wfF T removed selected,
    firstState, p1218_actual_output_state_portForm data wf Sᶜ (S \ D) false]
  exact p1218_currentCut_cPort_fixed_sdiff_iff wf.linePathWellFormed wf.parentAcyclic S D
    (Finset.mem_sdiff.mpr ⟨by simpa using (portsF (portsG p).val).property, survives⟩) hC

end Boltzmann.Molecule.RawIncidence
