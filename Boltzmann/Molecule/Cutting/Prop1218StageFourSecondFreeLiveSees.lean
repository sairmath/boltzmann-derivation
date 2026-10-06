module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeBonds
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion

/-!
# Original live segments in later states of the actual standalone output

Native visibility forces the first fixed output's port to be a bond,
hence its original segment was intact. The actual restriction and selected
deletion laws then transport later intactness through both standalone
outputs. The already proved intact visibility law retains the literal
original port and its direction, including at O-atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents
open OvSegment OvSegment.GeneralCutLinePath OvSegment.AffectedSegmentPorts

/-- A live sight line in a later state of the same second actual
standalone free output is an original live sight line after precisely the
same deletion. Both endpoint and port are decoded literally. -/
theorem p1218_stageFour_second_free_live_seesAtom
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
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
    ∀ (p : G.incidence.Port) (a : G.incidence.Atom),
      G.incidence.SegmentIntact
          (Finset.univ.filter (fun b => (atomsF (atomsG b).val).val ∉ D))
          (G.incidence.portEdge p) →
      G.incidence.SeesAtom p a →
        M.SegmentIntact (S \ D) (M.portEdge (portsF (portsG p).val).val) ∧
        M.SeesAtom (portsF (portsG p).val).val (atomsF (atomsG a).val).val := by
  classical
  intro M F wfF atomsF portsF T G atomsG portsG p a intact sees
  let N0 := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
  have seesF : F.incidence.SeesAtom (portsG p).val (atomsG a).val :=
    (p1218_actual_free_output_seesAtom_iff F wfF T p a).mp sees
  have bondF := F.incidence.edgeForm_eq_bond_of_seesAtom wfF.linePathWellFormed seesF
  obtain ⟨corr, _, form, _, _, sameBond, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  have literal : (corr (portsG p).val).val = (portsF (portsG p).val).val :=
    sameBond (portsG p).val bondF
  have originalBond : M.portForm S (portsF (portsG p).val).val = .bond := by
    have result := (form (portsG p).val).symm.trans bondF
    rwa [literal] at result
  have initialIntact : M.SegmentIntact S (M.portEdge (portsF (portsG p).val).val) :=
    ((M.portForm_eq_bond_iff S (portsF (portsG p).val).val).mp originalBond).1
  have originalSees : M.SeesAtom (portsF (portsG p).val).val
      (atomsF (atomsG a).val).val :=
    (p1218_stageFour_fixed_state_intact_sees_iff data wf S
      (portsG p).val (atomsG a).val initialIntact).mp seesF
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
  rw [secondState] at intact
  have firstIntact := (p1218_actual_free_output_segmentIntact_sdiff_iff
    F wfF T removed selected p).mp intact
  rw [firstState] at firstIntact
  have wholeIntact : N0.SegmentIntact (S \ D) (N0.portEdge (portsF (portsG p).val).val) :=
    (p1218_actual_output_state_segmentIntact data wf Sᶜ (S \ D) false (portsG p).val).mp firstIntact
  have unaffected : ¬ OriginalClassAffected wf.linePathWellFormed Sᶜ
      (M.maximalOvSegmentOf (M.portEdge (portsF (portsG p).val).val)) := by
    intro affected
    obtain ⟨b, member, outside⟩ :=
      ((ActualNestedConsumedMask.affected_iff wf.linePathWellFormed Sᶜ
        (M.portEdge (portsF (portsG p).val).val)).mp affected).1
    exact (Finset.mem_compl.mp outside) (initialIntact member)
  have carrier : N0.segmentAtoms (N0.portEdge (portsF (portsG p).val).val) =
      M.segmentAtoms (M.portEdge (portsF (portsG p).val).val) :=
    ActualNestedConsumedMask.cut_segmentAtoms wf.linePathWellFormed wf.parentAcyclic Sᶜ
      (portsF (portsG p).val).val unaffected
  refine ⟨?_, originalSees⟩
  change N0.segmentAtoms (N0.portEdge (portsF (portsG p).val).val) ⊆ S \ D at wholeIntact
  rwa [carrier] at wholeIntact

end Boltzmann.Molecule.RawIncidence
