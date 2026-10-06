module

public import Boltzmann.Molecule.Section14ClusterNativeConnectivity
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeLaterState

/-!
# The actual cluster free output retains the DOWN boundary condition

The two literal port decoders and the existing second-free C-fixed law
pull a hypothetical native C-bottom fixed end back to the original
current cluster piece. Its established boundary theorem excludes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents
noncomputable section

private theorem current_free_no_bottom (data : MoleculeData) (wf : data.WellFormed)
    (S A : Finset data.incidence.Atom)
    (source : data.incidence.NoCBottomFixedEndIn S A) :
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF B true
    G.incidence.NoCBottomFixedEnd := by
  intro F wfF atomsF B G
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let portsG := generalCutOutputPortEquiv F wfF B true
  obtain ⟨kindsF, ownerF, _, sidesF, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨kindsG, ownerG, _, sidesG, _⟩ := p1218_actual_output_literal_decoders F wfF B true
  intro port kind side fixed
  have selected : F.incidence.portAtom (portsG port).val ∈ B :=
    of_decide_eq_true (portsG port).property
  have originalMember : data.incidence.portAtom (portsF (portsG port).val).val ∈ A := by
    rw [ownerF]
    exact (Finset.mem_filter.mp selected).2
  have originalKind : data.incidence.atomKind (data.incidence.portAtom (portsF (portsG port).val).val) = .C := by
    rw [ownerF, ← kindsF, ownerG, ← kindsG]
    exact kind
  have originalSide : data.incidence.portSide (portsF (portsG port).val).val = .bottom :=
    ((sidesF (portsG port).val).symm.trans (sidesG port).symm).trans side
  have law := p1218_stageFour_second_free_cPort_fixed_sdiff_iff data wf S A ∅
    (Finset.empty_subset _) port (Finset.notMem_empty _) originalKind
  simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
  exact source _ originalMember originalKind originalSide
    (law.mp ((G.incidence.portForm_univ port).trans fixed))

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- Every actual current cluster selection satisfies the original-state
C-bottom boundary condition, including the root cluster. -/
theorem cluster_piece_no_c_bottom (cluster : M.data.incidence.DeletedCluster) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    data.incidence.NoCBottomFixedEndIn (remainingAt M member cluster) (piece M member cluster) := by
  by_cases atRoot : cluster = definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)
  · subst cluster
    exact root_piece_no_c_bottom M member hasAtom
  · exact nonroot_piece_no_c_bottom M member hasAtom cluster atRoot

/-- No C-bottom fixed end occurs on the literal current fixed-then-free
cluster output. This is derived from the actual original cluster state. -/
theorem native_piece_no_c_bottom (cluster : M.data.incidence.DeletedCluster) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    free.incidence.NoCBottomFixedEnd := by
  intro data wf S A fixed atoms B free
  exact current_free_no_bottom data wf S A (cluster_piece_no_c_bottom M member hasAtom cluster)

end
end Boltzmann.Molecule.Section14ClusterPieces
