module

public import Boltzmann.Molecule.Section14ClusterNativeRank
public import Boltzmann.Molecule.Section14RegularizedDown
public import Boltzmann.Molecule.Cutting.MultigraphCycle

/-!
# An original cyclic cluster forces a pair in the same native DOWN run

The original exact cluster's positive rank passes to its literal native
free output. Its proved connectedness, degree regime and boundary now
supply Proposition 12.2(3). Apply it to the supplied complete execution,
so the positive pair count belongs to the same block used for replay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

private theorem pair_positive (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (noBottom : data.incidence.NoCBottomFixedEnd)
    (degrees : ∃ joining : data.incidence.Atom, data.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ a : data.incidence.Atom, data.incidence.degreeIn Finset.univ a = 3 ∨ data.incidence.degreeIn Finset.univ a = 4)
    (positive : 0 < data.incidence.recollisionNumber wf.bondOrientation Finset.univ)
    {fin : DownState data.incidence} {t f pair : ℕ}
    (run : data.incidence.DownCountedRun data.incidence.initialDownState fin t f pair)
    (finished : fin.remaining = ∅) : 1 ≤ pair := by
  obtain ⟨joining, _, degrees⟩ := degrees
  have notTree : ¬ data.incidence.IsTreeMolecule := by
    intro tree
    exact ((mgcNoBondCycle_iff_not_isCyclic wf.linePathWellFormed wf.bondOrientation
      ⟨joining⟩ connected).mp tree.2.2) positive
  exact data.incidence.downProposition1223_first wf.linePathWellFormed wf.parentAcyclic regular
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo connected noBottom
    ⟨joining, Finset.mem_univ _⟩ run finished degrees (Or.inl notTree)

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

private theorem native_degree_range (cluster : M.data.incidence.DeletedCluster)
    (nonempty : (piece M member cluster).Nonempty) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∃ joining : free.incidence.Atom, free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ a : free.incidence.Atom, free.incidence.degreeIn Finset.univ a = 3 ∨ free.incidence.degreeIn Finset.univ a = 4 := by
  intro data wf S A fixed wfFixed atomsF B free
  have oneThree : ∃ joining : free.incidence.Atom, free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4 := by
    by_cases atRoot : cluster = definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)
    · subst cluster
      obtain ⟨joining, _, three, rest⟩ := native_root_piece_degrees M member hasAtom nonempty
      exact ⟨joining, three, fun a different => (rest a different).2⟩
    · obtain ⟨joining, _, three, rest⟩ := native_nonroot_piece_degrees M member hasAtom cluster atRoot
      exact ⟨joining, three, fun a different => (rest a different).2⟩
  obtain ⟨joining, three, rest⟩ := oneThree
  refine ⟨joining, three, ?_⟩
  intro a
  by_cases equal : a = joining
  · subst a; exact Or.inl three
  · exact Or.inr (rest a equal)

/-- Every complete native DOWN block of an original cyclic exact cluster
has a positive pair counter. Original positivity is used through the
actual graph embedding, not assumed again on the free output. -/
theorem native_cyclic_cluster_pair_positive
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (anchor : M.data.LayerCAtom M.data.layers.bounds.top)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top
      (M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor)) :
    let cluster := M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts anchor.val
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let B := Finset.univ.filter (fun a => (atomsF a).val ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ {fin : DownState free.incidence} {t f pair : ℕ},
      free.incidence.DownCountedRun free.incidence.initialDownState fin t f pair →
        fin.remaining = ∅ → 1 ≤ pair := by
  intro cluster data wf S A fixed wfFixed atomsF B free fin t f pair run finished
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have regularFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have noTwoData := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1 noTwo
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwoData Sᶜ false
  have nonempty : (piece M member cluster).Nonempty :=
    ⟨anchor.val.val, ((piece_partition M member).2.2 anchor.val cluster).mpr rfl⟩
  have degrees := native_degree_range M member hasAtom cluster nonempty
  exact pair_positive free (generalCutOutputData_wellFormed fixed wfFixed B true)
    (generalCutOutputData_isRegular fixed wfFixed B regularFixed true)
    (p1218_actual_output_noTwoOvSegments fixed wfFixed noTwoFixed B true)
    (native_piece_connected M member hasAtom cluster) (native_piece_no_c_bottom M member hasAtom cluster)
    degrees (positive.trans_le (native_exact_cluster_rho_le M member hasAtom presentations noTwo anchor)) run finished

end
end Boltzmann.Molecule.Section14ClusterPieces
