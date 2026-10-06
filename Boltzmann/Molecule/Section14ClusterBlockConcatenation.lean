module

public import Boltzmann.Molecule.Section14ClusterChronology
public import Boltzmann.Molecule.Section14ClusterDownRun
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun

/-!
# The actual cluster blocks concatenate through every original atom

The rooted rank states already match each block's source and target.
Concatenate the supplied blocks with their exact lists, including an empty
block when the selected root cluster has no atoms. The physical producer
therefore gives one complete original run in the literal cluster order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical RawIncidence HardSphere
open scoped NNReal
noncomputable section

namespace RawIncidence

/-- Concatenate blocks at their proved successive states and preserve the
literal block order. This also applies to the later refined good blocks. -/
theorem section14_concat_rank_blocks (M : RawIncidence) (n : ℕ)
    (state : ℕ → Finset M.Atom) (blocks : Fin n → M.proposition1217Run)
    (start : ∀ i, (blocks i).start = state i.val)
    (finish : ∀ i, (blocks i).remaining = state (i.val + 1)) :
    ∃ R : M.proposition1217Run, R.start = state 0 ∧ R.remaining = state n ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten := by
  induction n with
  | zero =>
      exact ⟨M.p1218_emptyRun (state 0), rfl, rfl, by simp [p1218_emptyRun]⟩
  | succ n ih =>
      obtain ⟨R, first, last, steps⟩ := ih (fun i => blocks i.castSucc)
        (fun i => start i.castSucc) (fun i => finish i.castSucc)
      let Q := blocks (Fin.last n)
      have middle : Q.start = R.remaining := (start (Fin.last n)).trans last.symm
      refine ⟨R.appendRun Q middle, first, ?_, ?_⟩
      · exact (R.appendRun_remaining Q middle).trans (finish (Fin.last n))
      · change R.steps ++ Q.steps = _
        rw [steps, List.ofFn_succ_last]
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        rfl

end RawIncidence
namespace Section14ClusterPieces

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The actual physical Choice 2 blocks consume every original atom in
rank order, with their literal block lists retained and no forbidden shape. -/
theorem physical_complete_cluster_run
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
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
        physical_cluster_down_original_run M member hasAtom reduction presentations contacts cluster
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

end Section14ClusterPieces
end
end Boltzmann.Molecule
