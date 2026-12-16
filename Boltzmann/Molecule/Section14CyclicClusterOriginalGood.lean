module

public import Boltzmann.Molecule.Section14CyclicClusterCopiedSupport
public import Boltzmann.Molecule.Section14NativeBlockOriginalGood

/-!
# Every original cyclic cluster supplies a good original Choice 2 block

The original physical input produces the recorded native tally. Replay
that same tally on the regularized original molecule, retaining its Three
prefix and the actual earlier free-reference witnesses. Both near/far
subcases now have a good piece on the ORIGINAL copied contact support.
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

/-- Every physical original cyclic cluster supplies an actual original
block with zero forbidden shapes and a good piece in each subcase. -/
theorem physical_cyclic_cluster_original_witnesses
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
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
      R.start = remainingAt M member cluster ∧
      R.remaining = remainingAt M member cluster \ piece M member cluster ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro cluster data boundary root original support
  let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
    hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
  let S := remainingAt M member cluster
  let A := piece M member cluster
  let fixed := generalCutOutputData data wf Sᶜ false
  let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let B := Finset.univ.filter (fun a => (atoms a).val ∈ A)
  let free := generalCutOutputData fixed wfFixed B true
  obtain ⟨fin, _, pair, T, _, _, _, _, positivePair, start, recorded, _, count, excluded, _⟩ :=
    physical_cyclic_cluster_copied_support_good M member hasAtom reduction presentations contacts anchor positive
  have nonempty : (piece M member cluster).Nonempty :=
    ⟨anchor.val.val, ((piece_partition M member).2.2 anchor.val cluster).mpr rfl⟩
  obtain ⟨joining, three, others⟩ := native_one_three M member hasAtom cluster nonempty
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have noTwo := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  have originalContacts : ∀ state ∈ support, ∀ atom,
      state ∈ (Section14RootSegment.presentations root original atom).definition73RegularContactStateSet epsilon := by
    rintro state ⟨originalState, contact, rfl⟩
    exact Section14RootSegment.stateCopy_regularContact root original epsilon originalState contact
  have pairCount := lt_of_lt_of_eq (Nat.zero_lt_one.trans_le positivePair) count.symm
  exact section14_native_block_original_witnesses data wf regular noTwo S A
    (piece_subset_remaining M member cluster) epsilon (Section14RootSegment.presentations root original)
    support originalContacts joining three others (native_piece_no_c_bottom M member hasAtom cluster)
    T fin start recorded excluded pairCount

/-- The existing reference API projects the SAME original pair witness. -/
theorem physical_cyclic_cluster_original_references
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
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ R : data.incidence.proposition1217Run,
      ∃ first second : Section14FreeReference data.incidence R.steps,
      R.start = remainingAt M member cluster ∧
      R.remaining = remainingAt M member cluster \ piece M member cluster ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro cluster data boundary root original support
  obtain ⟨R, first, second, _pair, rStart, rEnd, rFour, shapes, notSame, good⟩ :=
    physical_cyclic_cluster_original_witnesses M member hasAtom reduction presentations contacts anchor positive
  exact ⟨R, first, second, rStart, rEnd, rFour, shapes, notSame, good⟩

/-- The original edge-only API projects the SAME retained recorded
references, with its public statement unchanged. -/
theorem physical_cyclic_cluster_original_good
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
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ (R : data.incidence.proposition1217Run) (first second : data.incidence.Edge),
      R.start = remainingAt M member cluster ∧
      R.remaining = remainingAt M member cluster \ piece M member cluster ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (index : Fin 2),
        let ctx : GoodnessContext d data.incidence := ⟨epsilon,
          support ∩ nearFarCases d data.incidence epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces R.steps) := by
  intro cluster data boundary root original support
  obtain ⟨R, first, second, rStart, rEnd, rFour, shapes, _, good⟩ :=
    physical_cyclic_cluster_original_references M member hasAtom reduction presentations contacts anchor positive
  exact ⟨R, data.incidence.portEdge first.port, data.incidence.portEdge second.port,
    rStart, rEnd, rFour, shapes, good⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
