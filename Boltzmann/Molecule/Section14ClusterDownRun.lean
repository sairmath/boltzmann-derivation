module

public import Boltzmann.Molecule.Section14ClusterNativeNoFour
public import Boltzmann.Molecule.Section14RegularizedDown
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeDownRun

/-!
# Actual Choice 2 DOWN blocks replay on the regularized molecule

The physical input supplies NoTwo. Existing current-free DOWN constructs
one complete native execution and its literal twice-decoded original run.
The native zero-Four theorem applies to that same execution. Each replayed
piece is therefore Two, Three or ThirtyThreeA, and the remainder is exactly
the current state minus its selected cluster piece.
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

/-- Produce a complete actual cluster DOWN block and its exact replay on
the current regularized molecule, with zero Four count and only the three
allowed shapes. Both literal decoder maps are retained. -/
theorem physical_cluster_down_original_run
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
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
  have noTwo := M.section14RegularizedData_noTwoOvSegments member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
    (reduction.noTwoOvSegments_of_regularContact presentations contacts)
  obtain ⟨fin, t, f, pair, tally, nativeR, R, run, empty, start, tallyFour,
    nativeStart, nativeEnd, nativeSteps, rStart, rEnd, rSteps, rFour, _, shapes⟩ :=
    q1215_actual_current_free_down_original_run data wf regular noTwo S A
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

end
end Boltzmann.Molecule.Section14ClusterPieces
