module

public import Boltzmann.HardSphere.CanonicalStrictCollisionLinePair
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader
public import Boltzmann.Molecule.PhysicalCollisionWordBranch
public import Boltzmann.Molecule.ActualCollisionWordChronologicalGate
public import Mathlib.Data.List.OfFn

/-!
# The canonical actual strict-past word realizes a modified trajectory

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15,
Definition 4.3 and the complete Proposition 4.5 proof in Appendix A,
printed pages 27, 29--30, 35 and 186--188.

The word here is DEFINED from the increasing enumeration of actual
strict-past events and their actual ordered particle witnesses. Every
letter is pulled to the SAME original line through the SAME labeling.
The proof establishes source membership, the existing chronological gate
and the full physical output
for THIS word, not merely for an existential word of the same length.
Repeated physical pairs at different event indices remain different letters.

Only actual collisions are processed; no E-only rule forbidding ignored
contacts is used. Initial time zero, no events, and query-time incoming
values are handled separately. The proof needs neither a terminal
noncollision premise nor a molecule reduction or a quantitative bound.
It does not prove any governing-dependent source converse, oracle
soundness, measurable choice, T-map measurability or flow partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Filter Set Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

private def canonicalLineWordSlice
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M) (start count : ℕ)
    (bound : start + count ≤ regular.strictPastCollisionCount) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} :=
  List.ofFn fun index : Fin count =>
    regular.strictPastCollisionLinePair labels ⟨start + index.val, by omega⟩

private theorem canonicalLineWordSlice_zero
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M) (start : ℕ)
    (bound : start + 0 ≤ regular.strictPastCollisionCount) :
    canonicalLineWordSlice regular labels start 0 bound = [] := by
  simp only [canonicalLineWordSlice, List.ofFn_zero]

private theorem canonicalLineWordSlice_succ
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M) (start count : ℕ)
    (bound : start + (count + 1) ≤ regular.strictPastCollisionCount) :
    canonicalLineWordSlice regular labels start (count + 1) bound =
      regular.strictPastCollisionLinePair labels ⟨start, by omega⟩ ::
        canonicalLineWordSlice regular labels (start + 1) count (by omega) := by
  simp only [canonicalLineWordSlice, List.ofFn_succ, Fin.val_zero, Nat.add_zero]
  congr 1
  apply congrArg List.ofFn
  funext index
  apply congrArg (regular.strictPastCollisionLinePair labels)
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

namespace RegularTrajectoryOn

/-- The literal canonical word: one actual ordered event pair at each
strict chronological index, pulled through the supplied line labeling. -/
def strictPastCanonicalCollisionLineWord
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} :=
  List.ofFn (regular.strictPastCollisionLinePair labels)

/-- Its length is the number of original strict-past events. -/
theorem strictPastCanonicalCollisionLineWord_length
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M) :
    (regular.strictPastCanonicalCollisionLineWord labels).length =
      regular.strictPastCollisionCount := by
  simp only [strictPastCanonicalCollisionLineWord, List.length_ofFn]

/-- The exact letter reader, not an equal-cardinality matching of words. -/
theorem strictPastCanonicalCollisionLineWord_get
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling M)
    (index : Fin (regular.strictPastCanonicalCollisionLineWord labels).length) :
    (regular.strictPastCanonicalCollisionLineWord labels).get index =
      regular.strictPastCollisionLinePair labels
        (Fin.cast (regular.strictPastCanonicalCollisionLineWord_length labels) index) := by
  exact List.get_ofFn (regular.strictPastCollisionLinePair labels) index

end RegularTrajectoryOn

namespace ModifiedDynamicsCertificate

private theorem canonical_phases_eq_queryChart
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (query : ℝ≥0) (configuration : Configuration d M.lineCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line, configuration (labels line) =
      Kinetic.freeTransport (query : ℝ) (phases line)) :
    phases = definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ) configuration := by
  funext line
  rw [definition73PhysicalLineClockMeasurableEquiv_apply, reader line,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

private theorem canonical_interval_reader
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {a b : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (outgoing : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases (labels.symm particle))))) :
    ∀ query ∈ Ioc a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line) := by
  intro query inside line
  have full := certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
    interval outgoing inside
  rw [full]
  simp only [labels.symm_apply_apply, ← Kinetic.freeTransport_add, sub_add_cancel]

private theorem canonicalSuffix_source_output
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (finish : index.val + 1 + remaining = regular.strictPastCollisionCount)
      (phases : Definition73LinePhaseConfiguration d M)
      (_outgoing : Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport
          (regular.strictPastCollisionTime index : ℝ) (phases (labels.symm particle))))),
      let word := canonicalLineWordSlice regular labels (index.val + 1) remaining finish.le
      phases ∈ (definition73ActualCollisionWordBranch certificate.diameter_positive word).source ∧
        definition73ActualCollisionWordBranch certificate.diameter_positive word phases =
          definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
            (certificate.trajectory query) ∧
        definition73ActualCollisionWordChronologicalGate certificate.diameter_positive
          word (regular.strictPastCollisionTime index : ℝ) (query : ℝ) phases := by
  induction remaining with
  | zero =>
      intro index finish phases outgoing
      dsimp only
      rw [canonicalLineWordSlice_zero]
      have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
      have interval := regular.collisionFreeInterval_strictPast_terminal index isLast
      have reader := canonical_interval_reader certificate labels phases interval outgoing
      refine ⟨Set.mem_univ _, ?_, trivial⟩
      exact canonical_phases_eq_queryChart labels query (certificate.trajectory query)
        phases (reader query ⟨interval.1, le_rfl⟩)
  | succ remaining ih =>
      intro index finish phases outgoing
      have nextBound : index.val + 1 < regular.strictPastCollisionCount := by omega
      let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, nextBound⟩
      have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
        dsimp only [next]
        omega
      have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
      have reader := canonical_interval_reader certificate labels phases interval outgoing
      obtain ⟨source, selected, nextOutgoing⟩ := certificate.actualCanonicalEvent_fullUpdate
        labels regular next phases
        (reader (regular.strictPastCollisionTime next) ⟨interval.1, le_rfl⟩)
      let pair := regular.strictPastCollisionLinePair labels next
      let updated := definition73ActualCollisionBranch certificate.diameter_positive
        pair.1.1 pair.1.2 pair.2 phases
      have tail := ih next nextFinish updated nextOutgoing
      dsimp only
      rw [canonicalLineWordSlice_succ]
      refine ⟨⟨source, tail.1⟩, tail.2.1, ?_⟩
      change _ ∧ _ ∧ _ ∧ _
      rw [selected]
      exact ⟨source, (NNReal.coe_le_coe).2 interval.1.le,
        (NNReal.coe_lt_coe).2 (regular.strictPastCollisionTime_spec next).2, tail.2.2⟩

/-- THIS canonical actual-event word lies in its genuine unrestricted
source, satisfies the existing chronological gate, and has the full actual query output.
The query value is incoming;
a genuine terminal collision is not executed by this strict-past word. -/
theorem physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    let word := regular.strictPastCanonicalCollisionLineWord labels
    (fun line => initial (labels line)) ∈
        (definition73ActualCollisionWordBranch certificate.diameter_positive word).source ∧
      definition73ActualCollisionWordBranch certificate.diameter_positive word
          (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) ∧
      definition73ActualCollisionWordChronologicalGate certificate.diameter_positive
        word 0 (query : ℝ) (fun line => initial (labels line)) := by
  let phases : Definition73LinePhaseConfiguration d M := fun line => initial (labels line)
  have initialOutgoing
      (noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0) :
      Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
        (𝓝 (fun particle => Kinetic.freeTransport (0 : ℝ) (phases (labels.symm particle)))) := by
    have continuous := certificate.admissible.continuousAt_of_not_collisionAt noCollision
    have limit : Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
        (𝓝 (certificate.trajectory 0)) := continuous.continuousWithinAt.tendsto
    simpa only [phases, labels.apply_symm_apply, Kinetic.freeTransport_zero,
      certificate.initial] using limit
  have emptyWord (empty : regular.strictPastCollisionCount = 0) :
      regular.strictPastCanonicalCollisionLineWord labels = [] := by
    unfold RegularTrajectoryOn.strictPastCanonicalCollisionLineWord
    rw [List.ofFn_congr empty]
    exact List.ofFn_zero
  dsimp only
  by_cases queryZero : query = 0
  · subst query
    have empty : regular.strictPastCollisionCount = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro time member
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ time from zero_le))
        ((regular.mem_strictPastCollisionTimeFinset).mp member).2
    rw [emptyWord empty]
    refine ⟨Set.mem_univ _, ?_, trivial⟩
    apply canonical_phases_eq_queryChart labels 0 (certificate.trajectory 0) phases
    intro line
    simp only [certificate.initial, NNReal.coe_zero, Kinetic.freeTransport_zero, phases]
  have queryPositive : 0 < query :=
    lt_of_le_of_ne (show (0 : ℝ≥0) ≤ query from zero_le) (Ne.symm queryZero)
  by_cases empty : regular.strictPastCollisionCount = 0
  · have noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0 := by
      intro collision
      obtain ⟨index, _⟩ := regular.exists_strictPastCollisionTime_iff.mpr
        ⟨collision, queryPositive⟩
      have bound := index.isLt
      omega
    have interval := regular.collisionFreeInterval_strictPast_empty empty queryPositive
    have reader := canonical_interval_reader certificate labels phases interval
      (initialOutgoing noCollision)
    rw [emptyWord empty]
    refine ⟨Set.mem_univ _, ?_, trivial⟩
    exact canonical_phases_eq_queryChart labels query (certificate.trajectory query)
      phases (reader query ⟨queryPositive, le_rfl⟩)
  · have positiveCount : 0 < regular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
    let first : Fin regular.strictPastCollisionCount := ⟨0, positiveCount⟩
    have firstReader : ∀ line,
        certificate.trajectory (regular.strictPastCollisionTime first) (labels line) =
          Kinetic.freeTransport (regular.strictPastCollisionTime first : ℝ) (phases line) := by
      by_cases atZero : regular.strictPastCollisionTime first = 0
      · intro line
        simp only [atZero, certificate.initial, NNReal.coe_zero,
          Kinetic.freeTransport_zero, phases]
      · have firstPositive : 0 < regular.strictPastCollisionTime first :=
          lt_of_le_of_ne (show (0 : ℝ≥0) ≤ regular.strictPastCollisionTime first from zero_le)
            (Ne.symm atZero)
        have noCollision : ¬ Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory 0 := by
          intro collision
          obtain ⟨index, atZero'⟩ := regular.exists_strictPastCollisionTime_iff.mpr
            ⟨collision, queryPositive⟩
          have lower : regular.strictPastCollisionTime first ≤ regular.strictPastCollisionTime index :=
            regular.strictMono_strictPastCollisionTime.monotone (by
              change 0 ≤ index.val
              exact Nat.zero_le _)
          rw [atZero'] at lower
          exact (not_lt_of_ge lower) firstPositive
        have interval := regular.collisionFreeInterval_strictPast_initial first rfl firstPositive
        have reader := canonical_interval_reader certificate labels phases interval
          (initialOutgoing noCollision)
        exact reader (regular.strictPastCollisionTime first) ⟨firstPositive, le_rfl⟩
    obtain ⟨source, selected, outgoing⟩ := certificate.actualCanonicalEvent_fullUpdate
      labels regular first phases firstReader
    let pair := regular.strictPastCollisionLinePair labels first
    let updated := definition73ActualCollisionBranch certificate.diameter_positive
      pair.1.1 pair.1.2 pair.2 phases
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    have tail := canonicalSuffix_source_output certificate labels query regular
      (regular.strictPastCollisionCount - 1) first finish updated outgoing
    have split : regular.strictPastCanonicalCollisionLineWord labels =
        pair :: canonicalLineWordSlice regular labels (first.val + 1)
          (regular.strictPastCollisionCount - 1) finish.le := by
      have size : regular.strictPastCollisionCount =
          (regular.strictPastCollisionCount - 1) + 1 := by omega
      unfold RegularTrajectoryOn.strictPastCanonicalCollisionLineWord
      rw [List.ofFn_congr size, List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext index
      apply congrArg (regular.strictPastCollisionLinePair labels)
      apply Fin.ext
      dsimp only [Fin.cast, Fin.val_succ, first]
      omega
    rw [split]
    refine ⟨⟨source, tail.1⟩, tail.2.1, ?_⟩
    change _ ∧ _ ∧ _ ∧ _
    rw [selected]
    exact ⟨source, NNReal.zero_le_coe,
      (NNReal.coe_lt_coe).2 (regular.strictPastCollisionTime_spec first).2, tail.2.2⟩

end ModifiedDynamicsCertificate

end

end Boltzmann.HardSphere
