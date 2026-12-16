module

public import Boltzmann.Molecule.Section14ClusterGoodBlocks
public import Boltzmann.Molecule.Section14ClusterGoodTree

/-!
# Section 14.3 Choice 2 keyed on NoTwo instead of a physical trajectory

Locked source: arXiv:2408.07818v3, Section 14.3 Point 5 and (14.30), printed
pages 169--171, with Proposition 10.4(2) on printed pages 96--97.

The published Choice 2 chain (`physical_cluster_down_original_run` through
`physical_choice_two_operation`) takes one realizing
`AssociatedTopologicalReduction` together with regular contacts of its own
clock coordinates. Inside every proof that input is consumed ONLY through
`reduction.noTwoOvSegments_of_regularContact presentations contacts`, that
is, through the structural Proposition 10.4(2) property of the original
molecule; the copied regular-contact support itself is built from the
supplied presentation family, never from the trajectory.

This module restates the same chain keyed on `NoTwoOvSegments` of the
original exact T molecule. Every statement is the published one with the
trajectory, its horizon and its contact certificate removed; the proofs are
the published proofs with the derived NoTwo replaced by the supplied one.
Unrealizable classes are thereby admitted: Section14FixedTopNoTwoZero shows
that a NoTwo failure has zero retained fixed-top mass at every root.
No published statement or proof is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
open scoped NNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

section Down
open MoleculeData.GeneralCutComponents

/-- NoTwo-keyed `physical_cluster_down_original_run`: a complete actual
cluster DOWN block and its exact replay on the current regularized
molecule, with zero Four count and only the three allowed shapes. -/
theorem noTwo_cluster_down_original_run
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (cluster : M.data.incidence.DeletedCluster) (nonempty : (piece M member cluster).Nonempty) :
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
    let freeAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    ∃ (fin : DownState free.incidence) (t pair : ℕ) (tally : free.incidence.proposition1217Tally)
        (nativeR : fixed.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      free.incidence.DownCountedRun free.incidence.initialDownState fin t 0 pair ∧
      fin.remaining = ∅ ∧ tally.start = Finset.univ ∧ tally.fourCount = 0 ∧
      nativeR.start = Finset.univ ∧ nativeR.remaining = Finset.univ \ B ∧
      nativeR.steps = tally.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      R.start = S ∧ R.remaining = S \ A ∧
      R.steps = nativeR.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro data wf S A fixed wfFixed atoms decode B free freeAtoms freeDecode
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have noTwoData := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1 noTwo
  obtain ⟨fin, t, f, pair, tally, nativeR, R, run, empty, start, tallyFour,
    nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, rFour, _, shapes⟩ :=
    q1215_actual_current_free_down_original_run data wf regular noTwoData S A
      (piece_subset_remaining M member cluster) (cluster_piece_no_c_bottom M member hasAtom cluster)
  have zero := native_piece_four_count_zero M member hasAtom cluster nonempty run
  rw [zero] at run tallyFour
  have rZero : R.fourCount = 0 := rFour.trans tallyFour
  refine ⟨fin, t, pair, tally, nativeR, R, run, empty, start, tallyFour,
    nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, rZero, ?_⟩
  intro sa selected
  rcases shapes sa selected with two | three | four | pair
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · have absent := List.countP_eq_zero.mp rZero sa selected
    exact False.elim (absent (decide_eq_true four))
  · exact Or.inr (Or.inr pair)

/-- NoTwo-keyed `physical_cyclic_cluster_down_original_run`: a cyclic
cluster produces a complete native DOWN run with a positive pair count
and its identical literal replay on the regularized molecule. -/
theorem noTwo_cyclic_cluster_down_original_run
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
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
    let freeAtoms := generalCutOutputAtomEquiv fixed wfFixed B true
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    ∃ (fin : DownState free.incidence) (t pair : ℕ) (tally : free.incidence.proposition1217Tally)
        (nativeR : fixed.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      free.incidence.DownCountedRun free.incidence.initialDownState fin t 0 pair ∧
      fin.remaining = ∅ ∧ tally.start = Finset.univ ∧ tally.fourCount = 0 ∧
      nativeR.start = Finset.univ ∧ nativeR.remaining = Finset.univ \ B ∧
      nativeR.steps = tally.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      R.start = S ∧ R.remaining = S \ A ∧
      R.steps = nativeR.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = 0 ∧ 1 ≤ pair ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro cluster data wf S A fixed wfFixed atoms decode B free freeAtoms freeDecode
  have nonempty : (piece M member cluster).Nonempty :=
    ⟨anchor.val.val, ((piece_partition M member).2.2 anchor.val cluster).mpr rfl⟩
  obtain ⟨fin, t, pair, tally, nativeR, R, run, empty, start, tallyFour,
    nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, rFour, shapes⟩ :=
    noTwo_cluster_down_original_run M member hasAtom noTwo cluster nonempty
  have pairPositive := native_cyclic_cluster_pair_positive M member hasAtom presentations
    noTwo anchor positive run empty
  exact ⟨fin, t, pair, tally, nativeR, R, run, empty, start, tallyFour,
    nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, rFour, pairPositive, shapes⟩

end Down

section Recorded
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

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

/-- NoTwo-keyed `physical_cyclic_cluster_recorded_good`: a cyclic cluster
produces a complete literal native record, both reference edges and one
good piece in each subcase. -/
theorem noTwo_cyclic_cluster_recorded_good
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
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
    noTwo_cyclic_cluster_down_original_run M member hasAtom noTwo presentations anchor positive
  have nonempty : (piece M member cluster).Nonempty :=
    ⟨anchor.val.val, ((piece_partition M member).2.2 anchor.val cluster).mpr rfl⟩
  obtain ⟨joining, three, others⟩ := native_one_three M member hasAtom cluster nonempty
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have regularFixed := generalCutOutputData_isRegular data wf Sᶜ regular false
  have noTwoData := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1 noTwo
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

end Recorded

section Copied
open MoleculeData.GeneralCutComponents Section14CurrentFreeContact

/-- NoTwo-keyed `physical_cyclic_cluster_copied_support_good`: both native
subcases have a good piece on the actual image of the original copied
contact support of the supplied presentations. -/
theorem noTwo_cyclic_cluster_copied_support_good
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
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
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d free.incidence) :=
      currentFreeReader data wf S A d '' (Section14RootSegment.stateCopy root ''
        {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
          ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon})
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
  intro cluster data wf S A fixed wfFixed atoms decode B free boundary root original support
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  let child : free.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    Definition73AtomBranchPresentation.ofBottomPortPair wfFree.linePathWellFormed
      (free.incidence.bottomPortPair wfFree.atomsHaveTwoBottomPorts atom)
  obtain ⟨fin, t, pair, T, first, second, run, empty, positivePair, start, recorded,
    four, count, excluded, good⟩ :=
    noTwo_cyclic_cluster_recorded_good (d := d) (epsilon := epsilon) M member hasAtom noTwo
      presentations anchor positive child
  refine ⟨fin, t, pair, T, first, second, run, empty, positivePair, start, recorded,
    four, count, excluded, ?_⟩
  intro links layers index ctx
  apply (good links layers index).trans
  apply section14_goodCount_restrict epsilon _ links layers
  rintro state ⟨⟨copy, ⟨originalState, contact, rfl⟩, rfl⟩, chosenCase⟩
  refine ⟨?_, chosenCase⟩
  exact currentFreeReader_regularContact data wf S A d epsilon
    (Section14RootSegment.stateCopy root originalState)
    (Section14RootSegment.presentations root original)
    (Section14RootSegment.stateCopy_regularContact root original epsilon originalState contact) child

end Copied

section Original
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- NoTwo-keyed `physical_cyclic_cluster_original_witnesses`: every
original cyclic cluster supplies an actual original block with zero
forbidden shapes and a good piece in each subcase. -/
theorem noTwo_cyclic_cluster_original_witnesses
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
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
    noTwo_cyclic_cluster_copied_support_good (d := d) (epsilon := epsilon) M member hasAtom noTwo
      presentations anchor positive
  have nonempty : (piece M member cluster).Nonempty :=
    ⟨anchor.val.val, ((piece_partition M member).2.2 anchor.val cluster).mpr rfl⟩
  obtain ⟨joining, three, others⟩ := native_one_three M member hasAtom cluster nonempty
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have noTwoData := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1 noTwo
  have originalContacts : ∀ state ∈ support, ∀ atom,
      state ∈ (Section14RootSegment.presentations root original atom).definition73RegularContactStateSet epsilon := by
    rintro state ⟨originalState, contact, rfl⟩
    exact Section14RootSegment.stateCopy_regularContact root original epsilon originalState contact
  have pairCount := lt_of_lt_of_eq (Nat.zero_lt_one.trans_le positivePair) count.symm
  exact section14_native_block_original_witnesses data wf regular noTwoData S A
    (piece_subset_remaining M member cluster) epsilon (Section14RootSegment.presentations root original)
    support originalContacts joining three others (native_piece_no_c_bottom M member hasAtom cluster)
    T fin start recorded excluded pairCount

end Original

/-- NoTwo-keyed `physical_complete_cluster_run`: the actual Choice 2
blocks consume every original atom in rank order, with their literal block
lists retained and no forbidden shape. -/
theorem noTwo_complete_cluster_run
    (noTwo : M.data.incidence.NoTwoOvSegments) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let n := Fintype.card M.data.incidence.DeletedCluster
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      (∀ i, (blocks i).start = stateAfter M member i.val ∧
        (blocks i).remaining = stateAfter M member (i.val + 1)) ∧
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      ∀ entry ∈ R.steps,
        data.incidence.PieceIsTwo entry.1 entry.2 ∨ data.incidence.PieceIsThree entry.1 entry.2 ∨
          data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
  intro data n
  have entries (i : Fin n) : ∃ R : data.incidence.proposition1217Run,
      R.start = stateAfter M member i.val ∧ R.remaining = stateAfter M member (i.val + 1) ∧
      R.fourCount = 0 ∧
      ∀ entry ∈ R.steps,
        data.incidence.PieceIsTwo entry.1 entry.2 ∨ data.incidence.PieceIsThree entry.1 entry.2 ∨
          data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    obtain ⟨cluster, atRank, _⟩ := cluster_at_rank M member i.val i.isLt
    have advance : remainingAt M member cluster \ piece M member cluster =
        stateAfter M member (i.val + 1) := by
      rw [remainingAt_eq_stateAfter, stateAfter_remove_piece, atRank]
    have begin : remainingAt M member cluster = stateAfter M member i.val := by
      rw [remainingAt_eq_stateAfter, atRank]
    by_cases empty : piece M member cluster = ∅
    · refine ⟨data.incidence.p1218_emptyRun (remainingAt M member cluster), begin, ?_, rfl, ?_⟩
      · change remainingAt M member cluster = stateAfter M member (i.val + 1)
        simpa only [empty, Finset.sdiff_empty] using advance
      · intro entry impossible; exact False.elim (List.not_mem_nil impossible)
    · obtain ⟨_, _, _, _, _, R, _, _, _, _, _, _, _, start, finish, _, four, shapes⟩ :=
        noTwo_cluster_down_original_run M member hasAtom noTwo cluster
          (Finset.nonempty_iff_ne_empty.mpr empty)
      exact ⟨R, start.trans begin, finish.trans advance, four, shapes⟩
  choose blocks start finish four shapes using entries
  obtain ⟨R, rStart, rFinish, steps⟩ :=
    data.incidence.section14_concat_rank_blocks n (stateAfter M member) blocks start finish
  have allShapes : ∀ entry ∈ R.steps,
      data.incidence.PieceIsTwo entry.1 entry.2 ∨ data.incidence.PieceIsThree entry.1 entry.2 ∨
        data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry selected
    rw [steps, List.mem_flatten] at selected
    obtain ⟨list, memberList, memberEntry⟩ := selected
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp memberList
    exact shapes i entry memberEntry
  have noFour : R.fourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro entry selected
    rw [steps, List.mem_flatten] at selected
    obtain ⟨list, memberList, memberEntry⟩ := selected
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp memberList
    exact List.countP_eq_zero.mp (four i) entry memberEntry
  exact ⟨blocks, R, fun i => ⟨start i, finish i⟩,
    rStart.trans (stateAfter_zero M member), rFinish.trans (stateAfter_end M member), steps, noFour, allShapes⟩

/-- NoTwo-keyed `physical_cluster_good_witnesses`: the actual complete
original run together with its original near/far good certificate for
every positive exact cluster. -/
theorem noTwo_cluster_good_witnesses
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ _pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
        (first q).port (second q).port,
      ∃ R : data.incidence.proposition1217Run,
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
  intro data boundary root original support Q n
  obtain ⟨anchor, index, owns⟩ := cyclic_cluster_rank_embedding M member presentations
  obtain ⟨fallback, originalRun, endpoints, _, _, originalSteps, originalFour, originalShapes⟩ :=
    noTwo_complete_cluster_run M member hasAtom noTwo
  have fallbackMember (i : Fin n) (entry : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (selected : entry ∈ (fallback i).steps) : entry ∈ originalRun.steps := by
    rw [originalSteps, List.mem_flatten]
    exact ⟨(fallback i).steps, List.mem_ofFn.mpr ⟨i, rfl⟩, selected⟩
  have entries (i : Fin n) : ∃ R : data.incidence.proposition1217Run,
      R.start = stateAfter M member i.val ∧ R.remaining = stateAfter M member (i.val + 1) ∧
      R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ q : Q, index q = i → ∃ first second : Section14FreeReference data.incidence R.steps,
        ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
        ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
          (data.incidence.portEdge second.port) ∧
        ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
          1 ≤ (GoodnessContext.mk epsilon
            (support ∩ nearFarCases d data.incidence epsilon
              (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) j) links layers).goodCount
            (data.incidence.section14RecordedPieces R.steps) := by
    by_cases occupied : ∃ q : Q, index q = i
    · obtain ⟨q, atIndex⟩ := occupied
      have positive := (owns q).1.symm ▸ q.property
      obtain ⟨R, first, second, pairWitness, start, finish, four, shapes, notSame, good⟩ :=
        noTwo_cyclic_cluster_original_witnesses (d := d) (epsilon := epsilon) M member hasAtom noTwo
          presentations (anchor q) positive
      have atRank : rank M member
          (M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts (anchor q).val) = i.val :=
        (owns q).2.trans (congrArg Fin.val atIndex)
      refine ⟨R, ?_, ?_, four, shapes, ?_⟩
      · rw [start, remainingAt_eq_stateAfter, atRank]
      · rw [finish, remainingAt_eq_stateAfter, stateAfter_remove_piece, atRank]
      · intro other same
        have equal : other = q := index.injective (same.trans atIndex.symm)
        subst other
        exact ⟨first, second, pairWitness, notSame, good⟩
    · refine ⟨fallback i, (endpoints i).1, (endpoints i).2, ?_, ?_, ?_⟩
      · apply List.countP_eq_zero.mpr
        intro entry selected
        exact List.countP_eq_zero.mp originalFour entry (fallbackMember i entry selected)
      · intro entry selected
        exact originalShapes entry (fallbackMember i entry selected)
      · intro q equal
        exact False.elim (occupied ⟨q, equal⟩)
  choose blocks start finish four shapes certificates using entries
  have each (q : Q) := certificates (index q) q rfl
  choose first second pairWitnesses notSame good using each
  obtain ⟨R, rStart, rFinish, steps⟩ := data.incidence.section14_concat_rank_blocks n
    (stateAfter M member) blocks start finish
  have blockMember (entry : Finset data.incidence.Atom × Finset data.incidence.Atom) (selected : entry ∈ R.steps) :
      ∃ i : Fin n, entry ∈ (blocks i).steps := by
    rw [steps, List.mem_flatten] at selected
    obtain ⟨list, memberList, memberEntry⟩ := selected
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp memberList
    exact ⟨i, memberEntry⟩
  have noFour : R.fourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro entry selected
    obtain ⟨i, member⟩ := blockMember entry selected
    exact List.countP_eq_zero.mp (four i) entry member
  refine ⟨blocks, index, first, second, pairWitnesses, R, rStart.trans (stateAfter_zero M member),
    rFinish.trans (stateAfter_end M member), steps, noFour, ?_, notSame, good⟩
  intro entry selected
  obtain ⟨i, member⟩ := blockMember entry selected
  exact shapes i entry member

/-- NoTwo-keyed `physical_cluster_good_references`. -/
theorem noTwo_cluster_good_references
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ R : data.incidence.proposition1217Run,
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
  intro data boundary root original support Q n
  obtain ⟨blocks, index, first, second, _pairs, R, start, finish, record, four, shapes, notSame, good⟩ :=
    noTwo_cluster_good_witnesses (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  exact ⟨blocks, index, first, second, R, start, finish, record, four, shapes, notSame, good⟩

/-- NoTwo-keyed `physical_cluster_good_blocks`. -/
theorem noTwo_cluster_good_blocks
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n)
      (pairs : Q → data.incidence.Edge × data.incidence.Edge) (R : data.incidence.proposition1217Run),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (pairs q).1 (pairs q).2 j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
  intro data boundary root original support Q n
  obtain ⟨blocks, index, first, second, R, start, finish, record, four, shapes, _, good⟩ :=
    noTwo_cluster_good_references (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  exact ⟨blocks, index,
    (fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)),
    R, start, finish, record, four, shapes, good⟩

private theorem positive_count_le_atoms (member : MoleculeData.ExactIsTRepresentative p M)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster} ≤
        Fintype.card M.data.incidence.Atom := by
  obtain ⟨anchor, _, owns⟩ := cyclic_cluster_rank_embedding M member presentations
  apply Fintype.card_le_of_injective (fun q => (anchor q).val.val)
  intro a b equal
  have same : anchor a = anchor b := Subtype.ext (Subtype.ext equal)
  apply Subtype.ext
  exact (owns a).1.symm.trans ((congrArg
    (M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top) same).trans (owns b).1)

private theorem ratio_of_count (rho : ℤ) (cap count : ℕ)
    (bound : rho ≤ (cap : ℤ) * count) : (rho : ℝ) / (10 * (cap : ℝ)) ≤ count := by
  by_cases zero : cap = 0
  · simp [zero]
  have positive : 0 < (cap : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 10) positive)).mpr
  have realBound : (rho : ℝ) ≤ (cap : ℝ) * count := by exact_mod_cast bound
  have nonnegative : (0 : ℝ) ≤ (cap : ℝ) * count := by positivity
  nlinarith

private theorem output_shapes {N : RawIncidence}
    (path : N.LinePathWellFormed) (acyclic : N.ParentAcyclic) (regular : N.IsRegular)
    (R : N.proposition1217Run) (four : R.fourCount = 0)
    (shapes : ∀ entry ∈ R.steps, N.PieceIsTwo entry.1 entry.2 ∨ N.PieceIsThree entry.1 entry.2 ∨
      N.PieceIsThirtyThreeA entry.1 entry.2) :
    ∀ X ∈ N.section14RecordedPieces R.steps, X.IsElementary ∧
      ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour := by
  rintro X member
  obtain ⟨entry, inSteps, rfl⟩ := List.mem_map.mp member
  have shape : N.PieceIsTwo entry.1 entry.2 ∨ N.PieceIsThree entry.1 entry.2 ∨
      N.PieceIsFour entry.1 entry.2 ∨ N.PieceIsThirtyThreeA entry.1 entry.2 := by
    rcases shapes entry inSteps with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  have excluded := p1218_lower_finish_noExceptional shape
  rw [CutComponent.piece_remainderOf_isElementary_iff N path acyclic regular,
    CutComponent.piece_remainderOf_isThirtyThreeB_iff N path acyclic regular,
    CutComponent.piece_remainderOf_isFour_iff N path acyclic regular,
    CutComponent.piece_remainderOf_isFortyFour_iff N path acyclic regular]
  exact ⟨R.elementary entry inSteps, excluded.1,
    fun bad => List.countP_eq_zero.mp four entry inSteps (decide_eq_true bad), excluded.2⟩

/-- NoTwo-keyed `physical_choice_two_counted_operation`: the actual
Choice 2 tree counts every cyclic original cluster on the original copied
regular-contact support of the supplied presentations. -/
theorem noTwo_choice_two_counted_operation
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card M.data.incidence.Atom ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        Fintype.card {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
          0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster} ≤
          (GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule := by
  intro data boundary root original support
  obtain ⟨blocks, index, pairs, R, start, finish, record, four, shapes, good⟩ :=
    noTwo_cluster_good_blocks (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  have nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty := by
    obtain ⟨atom⟩ := hasAtom
    exact ⟨atom, Finset.mem_univ _⟩
  obtain ⟨tree, cases, branches⟩ := data.incidence.section14_cluster_good_tree R start finish nonempty
    blocks record index pairs epsilon support data.links data.layers
    (fun q j => good q data.links data.layers j)
  have cardinal := positive_count_le_atoms M member presentations
  refine ⟨tree, cases.trans_le (Nat.pow_le_pow_right (by decide) cardinal), ?_⟩
  intro branch
  obtain ⟨legal, output, count⟩ := branches branch
  let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
    hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  refine ⟨legal, output.symm ▸ output_shapes wf.linePathWellFormed wf.parentAcyclic regular R four shapes, ?_⟩
  exact count

/-- **NoTwo-keyed `physical_choice_two_operation`.** An exact T input whose
original molecule satisfies Proposition 10.4(2) satisfies Choice 2's
operation-sequence requirement (14.30) on the original copied
regular-contact support of the supplied presentations: at most 2^|M| legal
subcases, elementary outputs without 33B, Four or 44, and the printed
rho/(10 Gamma) good count. No realizing trajectory is assumed. -/
theorem noTwo_choice_two_operation
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card M.data.incidence.Atom ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal (baseState data.incidence support) ∧
        (∀ X ∈ (branch.run (baseState data.incidence support)).molecule,
          X.IsElementary ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFour ∧ ¬ X.IsFortyFour) ∧
        (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ) /
          (10 * (p.recollisionCap : ℝ)) ≤
          ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
            data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℝ) := by
  intro data boundary root original support
  let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
    0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
  obtain ⟨tree, cases, branches⟩ :=
    noTwo_choice_two_counted_operation (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  refine ⟨tree, cases, fun branch => ?_⟩
  obtain ⟨legal, shapes, count⟩ := branches branch
  refine ⟨legal, shapes, ?_⟩
  have rhoBound := section14_exactT_rho_le_cap_mul_cyclic_clusters M member
  have card : Fintype.card Q = (Finset.univ.filter fun cluster : M.data.ExactLayerCluster M.data.layers.bounds.top =>
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster).card :=
    Fintype.card_subtype _
  rw [← card] at rhoBound
  have castCount : (Fintype.card Q : ℤ) ≤
      ((GoodnessContext.mk epsilon (branch.run (baseState data.incidence support)).restriction
        data.links data.layers).goodCount (branch.run (baseState data.incidence support)).molecule : ℤ) := by
    exact_mod_cast count
  exact ratio_of_count _ _ _ (rhoBound.trans (mul_le_mul_of_nonneg_left castCount (by positivity)))

end
end Boltzmann.Molecule.Section14ClusterPieces
