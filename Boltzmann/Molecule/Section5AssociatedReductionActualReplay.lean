module

public import Boltzmann.Molecule.Section5AssociatedReductionReplay

/-!
# Genuine C-reductions replay their actual chronological histories

Source: Definitions 3.7--3.8 and 3.17, arXiv:2408.07818v3, pp.27--30.
The original event equivalence and parent-time order now construct the
ENTIRE successful chronological replay, not only isolated ready atoms.
The completed subset is exactly the given reduction's strictly-past atoms.
The initial empty subset, every insertion, every physical pair and the
final coverage are proved; no replay-success premise is supplied.

This is the real-reduction-to-replay direction with its reduction-induced
physical chart. It does not assert existence of an arbitrary reduction,
the converse geometric classification, or the Footnote-6 carrier convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem replay_append
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {initial middle final : AtomSubmolecule data}
    {first second : List (DistinctParticlePair data.incidence.lineCount)}
    (left : Section5PrescribedAtomReplay data labels initial first middle)
    (right : Section5PrescribedAtomReplay data labels middle second final) :
    Section5PrescribedAtomReplay data labels initial (first ++ second) final := by
  induction left with
  | nil => exact right
  | cons pair atom ready intersects rest ih =>
      exact .cons pair atom ready intersects (ih right)

private theorem replay_ofFn_of_steps
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence} {count : ℕ}
    (pairs : Fin count → DistinctParticlePair data.incidence.lineCount)
    (completed : ℕ → AtomSubmolecule data)
    (step : ∀ index : Fin count,
      Section5PrescribedAtomReplay data labels (completed index.val) [pairs index]
        (completed (index.val + 1))) :
    Section5PrescribedAtomReplay data labels (completed 0) (List.ofFn pairs)
      (completed count) := by
  have prefixReplay (length : ℕ) (bounded : length ≤ count) :
      Section5PrescribedAtomReplay data labels (completed 0)
        (List.ofFn fun index : Fin length =>
          pairs ⟨index.val, Nat.lt_of_lt_of_le index.isLt bounded⟩) (completed length) := by
    induction length with
    | zero => simpa only [List.ofFn_zero] using
        (Section5PrescribedAtomReplay.nil (data := data) (labels := labels) (completed 0))
    | succ length ih =>
        rw [List.ofFn_succ', List.concat_eq_append]
        exact replay_append (ih (by omega)) (step ⟨length, by omega⟩)
  simpa only using prefixReplay count le_rfl

namespace AssociatedTopologicalReduction

/-- A genuine C-only reduction successfully replays the real incoming
history to exactly its actual strictly-completed ambient atoms. -/
theorem section5_actualHistory_replays_completedBefore
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma (associatedTransportTime data tau))
    (onlyC : data.IsCMolecule) :
    regular.Section5ReplaysTo r.lineParticleEquiv
      (r.completedBefore (associatedTransportTime data tau)) := by
  classical
  let atomAt : Fin regular.strictPastCollisionCount → data.incidence.Atom :=
    fun index => (r.section5StrictReplayAtom regular index).1
  let pairAt : Fin regular.strictPastCollisionCount →
      DistinctParticlePair data.incidence.lineCount := fun index =>
    distinctParticlePair (regular.strictPastCollisionOrderedPair index).1.1
      (regular.strictPastCollisionOrderedPair index).1.2
      (regular.strictPastCollisionOrderedPair index).2
  let completed (count : ℕ) : AtomSubmolecule data :=
    (Finset.univ.filter (fun index : Fin regular.strictPastCollisionCount => index.val < count)).image
      atomAt
  have initial : completed 0 = ∅ := by simp [completed]
  have atEvent (index : Fin regular.strictPastCollisionCount) :
      completed index.val = r.completedBefore (regular.strictPastCollisionTime index) := by
    ext atom
    rw [r.section5_completedBefore_iff_exists_strictReplayAtom regular onlyC _
      (regular.strictPastCollisionTime_spec index).2.le]
    simp only [completed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨earlier, before, same⟩
      exact ⟨earlier, same, regular.strictMono_strictPastCollisionTime before⟩
    · rintro ⟨earlier, same, before⟩
      exact ⟨earlier, regular.strictMono_strictPastCollisionTime.lt_iff_lt.mp before, same⟩
  have stepSet (index : Fin regular.strictPastCollisionCount) :
      completed (index.val + 1) = insert (atomAt index) (completed index.val) := by
    ext atom
    simp only [completed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨earlier, before, same⟩
      by_cases equal : earlier.val = index.val
      · have indices : earlier = index := Fin.ext equal
        exact Or.inl (same.symm.trans (congrArg atomAt indices))
      · exact Or.inr ⟨earlier, by omega, same⟩
    · rintro (same | ⟨earlier, before, same⟩)
      · exact ⟨index, by omega, same.symm⟩
      · exact ⟨earlier, by omega, same⟩
  have final : completed regular.strictPastCollisionCount =
      r.completedBefore (associatedTransportTime data tau) := by
    ext atom
    rw [r.section5_completedBefore_iff_exists_strictReplayAtom regular onlyC _ le_rfl]
    simp only [completed, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨index, _before, same⟩
      exact ⟨index, same, (regular.strictPastCollisionTime_spec index).2⟩
    · rintro ⟨index, same, _before⟩
      exact ⟨index, index.isLt, same⟩
  have steps (index : Fin regular.strictPastCollisionCount) :
      Section5PrescribedAtomReplay data r.lineParticleEquiv (completed index.val) [pairAt index]
        (completed (index.val + 1)) := by
    rw [stepSet]
    apply Section5PrescribedAtomReplay.cons (pairAt index) (atomAt index)
    · rw [atEvent]
      exact r.section5StrictReplayAtom_enabled regular index
    · exact r.section5StrictReplayAtom_intersects regular index
    · exact .nil _
  have replay := replay_ofFn_of_steps pairAt completed steps
  rw [initial, final] at replay
  unfold RegularTrajectoryOn.Section5ReplaysTo RegularTrajectoryOn.section5DistinctCollisionWord
    RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn]
  exact replay

end AssociatedTopologicalReduction
end
end Boltzmann.Molecule

