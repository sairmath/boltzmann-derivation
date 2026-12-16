module

public import Boltzmann.HardSphere.Section5PrescribedHistoryReplay
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore
public import Boltzmann.Molecule.AssociatedReductionCollisionPair
public import Boltzmann.Molecule.AssociatedReductionLineParticleEquiv

/-!
# Every actual finite prefix of a C-reduction supplies its own full replay

Source: Definitions 3.7--3.8 and 3.17, arXiv:2408.07818v3, pp.27--30.
The chronological physical collision event is pulled through the GIVEN
genuine reduction's exact collision equivalence. Its atom, event time and
physical pair are proved to match. The normalized chart is the reduction's
derived actual particle-owner chart, not an arbitrary independent labeling.
Every query up to the ORIGINAL associated horizon is allowed. Each strict
prefix collision is included into that exact horizon using its actual time
and the query bound, never a different trajectory or invented event.
The final theorem constructs full successful replay to completedBefore query.
This is a semantic bridge for actual reductions, not a reduction oracle.
Terminal events remain excluded from the strict incoming history, including
at query zero. The converse geometric classification and Footnote-6 layer
completion remain separate; no arbitrary-trajectory reduction is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
  {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
  (r : AssociatedTopologicalReduction data epsilon gamma tau)
  (regular : RegularTrajectoryOn epsilon gamma query)
  (queryBound : query ≤ associatedTransportTime data tau)

/-- The ambient C-atom corresponding to the SAME actual chronologically
enumerated strict collision occurrence. -/
def section5PrefixReplayAtom (index : Fin regular.strictPastCollisionCount) :
    data.incidence.CollisionAtom :=
  r.events.collisionEquiv.symm ⟨regular.strictPastCollisionTime index,
    ⟨⟨zero_le, (regular.strictPastCollisionTime_spec index).2.le.trans queryBound⟩,
      (regular.strictPastCollisionTime_spec index).1⟩⟩

/-- The original reduction's clock at the replay atom is the original
sorted physical collision time, without any time alignment premise. -/
theorem section5PrefixReplayAtom_time (index : Fin regular.strictPastCollisionCount) :
    r.events.eventTime (r.section5PrefixReplayAtom regular queryBound index).1 =
      regular.strictPastCollisionTime index := by
  rw [r.events.collision_time]
  exact congrArg (fun event : CollisionOccurrenceOn epsilon gamma
    (associatedTransportTime data tau) => event.time)
      (r.events.collisionEquiv.apply_symm_apply
        ⟨regular.strictPastCollisionTime index,
          ⟨⟨zero_le, (regular.strictPastCollisionTime_spec index).2.le.trans queryBound⟩,
            (regular.strictPastCollisionTime_spec index).1⟩⟩)

/-- Distinct actual chronological events name distinct original C-atoms. -/
theorem section5PrefixReplayAtom_injective :
    Function.Injective (fun index => (r.section5PrefixReplayAtom regular queryBound index).1) := by
  intro first second equal
  apply regular.strictPastCollisionTime.injective
  rw [← r.section5PrefixReplayAtom_time regular queryBound first,
    ← r.section5PrefixReplayAtom_time regular queryBound second]
  exact congrArg r.events.eventTime equal

/-- The event's real physical pair intersects the replay atom on its two
actual particle lines in the reduction-induced normalized chart. -/
theorem section5PrefixReplayAtom_intersects (index : Fin regular.strictPastCollisionCount) :
    NormalizedParticlePairIntersectsAtAtom data r.lineParticleEquiv
      (distinctParticlePair (regular.strictPastCollisionOrderedPair index).1.1
        (regular.strictPastCollisionOrderedPair index).1.2
        (regular.strictPastCollisionOrderedPair index).2)
      (r.section5PrefixReplayAtom regular queryBound index).1 := by
  let atom := r.section5PrefixReplayAtom regular queryBound index
  let presentation := r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom.1
  obtain ⟨normal, collision⟩ :=
    r.exists_collisionAtPair_incomingPieceParticles presentation atom.2
  have timeEq : r.events.eventTime atom.1 = regular.strictPastCollisionTime index :=
    r.section5PrefixReplayAtom_time regular queryBound index
  rw [timeEq] at collision
  have pairEq :=
    (regular.strictPastCollisionOccurrenceEquiv index).1.particlePair_eq_of_collisionAtPair
      collision
  rw [regular.strictPastCollisionOrderedPair_particlePair index,
    r.segmentPiece_particle_eq_lineParticle,
    r.segmentPiece_particle_eq_lineParticle] at pairEq
  refine ⟨data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst),
    data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond),
    pairEq, ?_, ?_⟩
  · exact ⟨presentation.bottomFirst,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomFirst_mem).1, rfl⟩
  · exact ⟨presentation.bottomSecond,
      ((data.incidence.mem_bottomPortsAt atom.1 _).mp presentation.bottomSecond_mem).1, rfl⟩

/-- Readiness follows from actual reduction parent-time order at the real
event time. It is not a hypothesis chosen to make replay succeed. -/
theorem section5PrefixReplayAtom_enabled (index : Fin regular.strictPastCollisionCount) :
    IsEnabledNextCollisionAtom data
      (r.completedBefore (regular.strictPastCollisionTime index))
      (r.section5PrefixReplayAtom regular queryBound index).1 := by
  rw [← r.section5PrefixReplayAtom_time regular queryBound index]
  exact r.isEnabledNextCollisionAtom_completedBefore (r.section5PrefixReplayAtom regular queryBound index)

/-- Every strictly completed atom of a C-only actual reduction is the
atom of a literal earlier chronological event, and conversely. -/
theorem section5_completedBefore_iff_exists_prefixReplayAtom
    (onlyC : data.IsCMolecule) (time : ℝ≥0)
    (bounded : time ≤ query) (atom : data.incidence.Atom) :
    atom ∈ r.completedBefore time ↔
      ∃ index : Fin regular.strictPastCollisionCount,
        (r.section5PrefixReplayAtom regular queryBound index).1 = atom ∧
          regular.strictPastCollisionTime index < time := by
  classical
  simp only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro before
    let event := r.events.collisionEquiv ⟨atom, onlyC atom⟩
    have eventTime : event.time = r.events.eventTime atom :=
      (r.events.collision_time ⟨atom, onlyC atom⟩).symm
    let strictEvent : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} :=
      ⟨⟨event.time, ⟨⟨zero_le, by rw [eventTime]; exact (before.trans_le bounded).le⟩,
        event.collisionAt⟩⟩, by change event.time < query; rw [eventTime]; exact before.trans_le bounded⟩
    obtain ⟨index, same⟩ := regular.strictPastCollisionOccurrenceEquiv.surjective strictEvent
    have atomEq : r.section5PrefixReplayAtom regular queryBound index = ⟨atom, onlyC atom⟩ := by
      apply r.events.collisionEquiv.injective
      rw [section5PrefixReplayAtom, Equiv.apply_symm_apply]
      apply Subtype.ext
      exact congrArg (fun occurrence : {event : CollisionOccurrenceOn epsilon gamma query //
        event.time < query} => occurrence.1.time) same
    refine ⟨index, congrArg Subtype.val atomEq, ?_⟩
    rw [← r.section5PrefixReplayAtom_time regular queryBound index, atomEq]
    exact before
  · rintro ⟨index, same, before⟩
    rw [← same, r.section5PrefixReplayAtom_time regular queryBound index]
    exact before

end
end Boltzmann.Molecule.AssociatedTopologicalReduction

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem prefixReplay_append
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

private theorem prefixReplay_ofFn_of_steps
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
        exact prefixReplay_append (ih (by omega)) (step ⟨length, by omega⟩)
  simpa only using prefixReplay count le_rfl

namespace AssociatedTopologicalReduction

/-- At EVERY query in the original associated horizon, a genuine C-only
reduction successfully replays the real incoming history to exactly its
actual strictly-completed ambient atoms. No replay premise is supplied. -/
theorem section5_actualPrefix_replays_completedBefore
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (regular : RegularTrajectoryOn epsilon gamma query)
    (queryBound : query ≤ associatedTransportTime data tau)
    (onlyC : data.IsCMolecule) :
    regular.Section5ReplaysTo r.lineParticleEquiv
      (r.completedBefore query) := by
  classical
  let atomAt : Fin regular.strictPastCollisionCount → data.incidence.Atom :=
    fun index => (r.section5PrefixReplayAtom regular queryBound index).1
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
    rw [r.section5_completedBefore_iff_exists_prefixReplayAtom regular queryBound onlyC _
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
      r.completedBefore query := by
    ext atom
    rw [r.section5_completedBefore_iff_exists_prefixReplayAtom regular queryBound onlyC _ le_rfl]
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
      exact r.section5PrefixReplayAtom_enabled regular queryBound index
    · exact r.section5PrefixReplayAtom_intersects regular queryBound index
    · exact .nil _
  have replay := prefixReplay_ofFn_of_steps pairAt completed steps
  rw [initial, final] at replay
  unfold RegularTrajectoryOn.Section5ReplaysTo RegularTrajectoryOn.section5DistinctCollisionWord
    RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn]
  exact replay

end AssociatedTopologicalReduction
end
end Boltzmann.Molecule

