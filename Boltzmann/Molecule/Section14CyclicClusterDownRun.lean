module

public import Boltzmann.Molecule.Section14ClusterDownRun
public import Boltzmann.Molecule.Section14ClusterNativePair

/-!
# Physical cyclic clusters produce actual positive-pair replay blocks

Discharge NoTwo from the original physical regular-contact input. Keep the
complete native execution, its tally and both literal replay maps already
produced for the cluster. The native rank comparison and Proposition
12.2(3) force a pair in this same block, alongside its zero Four count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents
open scoped NNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- An original physically realized cyclic cluster produces a complete
actual native DOWN run with a positive pair count and its identical
literal replay on the regularized molecule. -/
theorem physical_cyclic_cluster_down_original_run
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
    physical_cluster_down_original_run M member hasAtom reduction presentations contacts cluster nonempty
  have pairPositive := native_cyclic_cluster_pair_positive M member hasAtom presentations
    (reduction.noTwoOvSegments_of_regularContact presentations contacts) anchor positive run empty
  exact ⟨fin, t, pair, tally, nativeR, R, run, empty, start, tallyFour,
    nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, rFour, pairPositive, shapes⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
