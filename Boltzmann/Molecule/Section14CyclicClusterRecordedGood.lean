module

public import Boltzmann.Molecule.Section14CyclicClusterDownRun
public import Boltzmann.Molecule.Section14UniqueThreeRecordedGood

/-!
# Actual cyclic cluster DOWN has a good recorded native tally

Original physical contacts supply NoTwo. Original exact cluster rho
forces a pair in its actual native execution. The unique-three geometry
then produces both reference edges and a good count on each subcase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped NNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

private theorem native_one_three (cluster : M.data.incidence.DeletedCluster)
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
      ∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4 := by
  intro data wf S A fixed wfFixed atomsF B free
  have oneThree : ∃ joining : free.incidence.Atom, free.incidence.degreeIn Finset.univ joining = 3 ∧
      ∀ a : free.incidence.Atom, a ≠ joining → free.incidence.degreeIn Finset.univ a = 4 := by
    by_cases atRoot : cluster = definition57ExactClusterOfLine M (M.section14RootLine member.2.2.2.1)
    · subst cluster
      obtain ⟨joining, _, three, rest⟩ := native_root_piece_degrees M member hasAtom nonempty
      exact ⟨joining, three, fun a different => (rest a different).2⟩
    · obtain ⟨joining, _, three, rest⟩ := native_nonroot_piece_degrees M member hasAtom cluster atRoot
      exact ⟨joining, three, fun a different => (rest a different).2⟩
  exact oneThree

/-- An original physical cyclic cluster produces a complete literal native
record, both reference edges and one good piece in each subcase. -/
theorem physical_cyclic_cluster_recorded_good
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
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
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    ∀ child : free.incidence.Definition73AtomBranchPresentationFamily,
    let support : Set (Definition94Variables d free.incidence) :=
      {state | ∀ atom, state ∈ (child atom).definition73RegularContactStateSet epsilon}
    ∃ (fin : DownState free.incidence) (t pair : ℕ) (T : free.incidence.proposition1217Tally)
        (first second : free.incidence.Edge),
      free.incidence.DownCountedRun free.incidence.initialDownState fin t 0 pair ∧
      fin.remaining = ∅ ∧ 1 ≤ pair ∧ T.start = Finset.univ ∧
      free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin ∧
      T.fourCount = 0 ∧
      (T.steps.countP fun entry => decide (free.incidence.PieceIsThirtyThreeA entry.1 entry.2)) = pair ∧
      (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
        ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) ∧
      ∀ (links : InitialLinkData free.incidence) (layers : LayerData free.incidence) (index : Fin 2),
        let ctx : GoodnessContext d free.incidence := ⟨epsilon,
          support ∩ nearFarCases d free.incidence epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (free.incidence.section14RecordedPieces T.steps) := by
  intro cluster data wf S A fixed wfFixed atoms decode B free child support
  obtain ⟨fin, t, pair, _, _, _, run, empty, _, _, _, _, _, _, _, _, _, pairPositive, _⟩ :=
    physical_cyclic_cluster_down_original_run M member hasAtom reduction presentations contacts anchor positive
  have nonempty : (piece M member cluster).Nonempty :=
    ⟨anchor.val.val, ((piece_partition M member).2.2 anchor.val cluster).mpr rfl⟩
  obtain ⟨joining, three, others⟩ := native_one_three M member hasAtom cluster nonempty
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have regularFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have noTwoData := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  have noTwoFixed := p1218_actual_output_noTwoOvSegments data wf noTwoData Sᶜ false
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  obtain ⟨T, first, second, start, recorded, four, count, excluded, good⟩ :=
    free.incidence.section14_one_three_recorded_good wfFree.linePathWellFormed wfFree.parentAcyclic
      (generalCutOutputData_isRegular fixed wfFixed B regularFixed true)
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
      (p1218_actual_output_noTwoOvSegments fixed wfFixed noTwoFixed B true)
      (native_piece_no_c_bottom M member hasAtom cluster) joining three others run empty pairPositive epsilon child
  exact ⟨fin, t, pair, T, first, second, run, empty, pairPositive,
    start, recorded, four, count, excluded, good⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
