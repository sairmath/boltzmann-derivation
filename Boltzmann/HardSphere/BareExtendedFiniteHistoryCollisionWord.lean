module

public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ActualCollisionFreeIntervalGate
public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Boltzmann.Molecule.ActualCollisionWordOpenGapGate
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage

/-!
# A genuine collision word for a bare finite E-history

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Remark 4.2 and Appendix A, printed pages 27, 35 and 186--188.
The actual strict-past collisions of a supplied regular E-certificate
are processed in their literal increasing order. Each event supplies its
actual selected contact time, complete two-line update and full outgoing
right limit. The certificate's free-flight law derives the entire next
incoming state and the genuine all-pair open-gap exclusion.

The word has EXACTLY the actual strict-past collision count. A collision
at zero is processed when the query is positive; a collision at the query
is not processed, retaining the incoming path value. Zero query and the
empty event list are treated separately, without assuming a nonempty gap.
Every original physical label and complementary phase coordinate remains.

No associated topological reduction, initial noncollision, separation,
boundary genericity, supplied phase alignment, or Alexander input is used.
The regular-horizon finite-history hypothesis is explicit. This proves
coverage of a GIVEN certificate, not trajectory existence, word-code
uniqueness, disjoint sources or a global physical measure law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Classical Filter Set Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

private theorem sameClock_openGapGate
    {M : RawIncidence} {d : ℕ} (epsilon clock : ℝ)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionOpenGapGate epsilon clock clock phases := by
  intro first second different member inside
  exact (not_lt_of_ge inside.1.le) inside.2

private theorem phases_eq_queryChart_of_reader
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (query : ℝ≥0) (configuration : Configuration d M.lineCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line, configuration (labels line) =
      Kinetic.freeTransport (query : ℝ) (phases line)) :
    phases = definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ) configuration := by
  funext line
  rw [definition73PhysicalLineClockMeasurableEquiv_apply, reader line,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

private theorem actualEvent_fullUpdate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {time : ℝ≥0} (event : CollisionAt epsilon certificate.trajectory time)
    (reader : ∀ line, certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line)) :
    ∃ pair : {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      phases ∈ (definition73ActualCollisionBranch certificate.diameter_positive
        pair.1.1 pair.1.2 pair.2).source ∧
      definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) =
        (time : ℝ) ∧
      Tendsto certificate.trajectory (𝓝[Ioi time] time)
        (𝓝 (fun particle => Kinetic.freeTransport (time : ℝ)
          (definition73ActualCollisionBranch certificate.diameter_positive
            pair.1.1 pair.1.2 pair.2 phases (labels.symm particle)))) := by
  obtain ⟨first, second, normal, collision⟩ := event
  let left := labels.symm first
  let right := labels.symm second
  have different : left ≠ right :=
    fun equal => collision.discontinuities.distinct (labels.symm.injective equal)
  have collision' : CollisionAtPair epsilon certificate.trajectory time
      (labels left) (labels right) normal := by
    simpa only [left, right, labels.apply_symm_apply] using collision
  obtain ⟨domain, selected, outgoing⟩ :=
    actualCollision_selectedTime_and_twoLineUpdate_rightGerm
      certificate.diameter_positive certificate.admissible labels phases collision' reader
  refine ⟨⟨(left, right), different⟩, domain, selected, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro particle
  have coordinate := (tendsto_pi_nhds.mp outgoing) (labels.symm particle)
  simpa only [labels.apply_symm_apply, definition73ActualCollisionBranch_apply] using coordinate

private theorem strictPastSuffix_collisionWord
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (_finish : index.val + 1 + remaining = regular.strictPastCollisionCount)
      (phases : Definition73LinePhaseConfiguration d M)
      (_outgoing : Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport
          (regular.strictPastCollisionTime index : ℝ) (phases (labels.symm particle))))),
      ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        word.length = remaining ∧
        definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
          (regular.strictPastCollisionTime index : ℝ) (query : ℝ) phases ∧
        definition73ActualCollisionWordBranch certificate.diameter_positive word phases =
          definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
            (certificate.trajectory query) := by
  induction remaining with
  | zero =>
      intro index finish phases outgoing
      have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
      have interval := regular.collisionFreeInterval_strictPast_terminal index isLast
      obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
        labels phases interval outgoing
      refine ⟨[], rfl, gap, ?_⟩
      exact phases_eq_queryChart_of_reader labels query (certificate.trajectory query)
        phases (reader query ⟨interval.1, le_rfl⟩)
  | succ remaining ih =>
      intro index finish phases outgoing
      have nextBound : index.val + 1 < regular.strictPastCollisionCount := by omega
      let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, nextBound⟩
      have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
        dsimp only [next]
        omega
      have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
      obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
        labels phases interval outgoing
      obtain ⟨pair, source, selected, nextOutgoing⟩ := actualEvent_fullUpdate
        certificate labels phases (regular.strictPastCollisionTime_spec next).1
        (reader (regular.strictPastCollisionTime next) ⟨interval.1, le_rfl⟩)
      let updated := definition73ActualCollisionBranch certificate.diameter_positive
        pair.1.1 pair.1.2 pair.2 phases
      obtain ⟨word, length, admitted, output⟩ :=
        ih next nextFinish updated nextOutgoing
      refine ⟨pair :: word, ?_, ?_, ?_⟩
      · simpa only [List.length_cons] using congrArg Nat.succ length
      · change phases ∈ (definition73ActualCollisionBranch certificate.diameter_positive
            pair.1.1 pair.1.2 pair.2).source ∧
          (regular.strictPastCollisionTime index : ℝ) ≤
            definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) ∧
          definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) <
            (query : ℝ) ∧
          definition73ActualCollisionOpenGapGate epsilon
            (regular.strictPastCollisionTime index : ℝ)
            (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
            phases ∧
          definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
            (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
            (query : ℝ) updated
        rw [selected]
        exact ⟨source, NNReal.coe_le_coe.mpr interval.1.le,
          NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec next).2, gap, admitted⟩
      · exact output

/-- Every supplied bare E-certificate with finite actual history through
the query has a genuine open-gap word of EXACT strict-past event length.
The incoming query value and every original physical label are preserved. -/
theorem physicalQuery_collisionWord_of_regularTrajectoryOn
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      word.length = regular.strictPastCollisionTimeFinset.card ∧
      definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
        0 (query : ℝ) (fun line => initial (labels line)) ∧
      definition73ActualCollisionWordBranch certificate.diameter_positive word
          (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
  let phases : Definition73LinePhaseConfiguration d M := fun line => initial (labels line)
  have initialOutgoing (noCollision : ¬ CollisionAt epsilon certificate.trajectory 0) :
      Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
        (𝓝 (fun particle => Kinetic.freeTransport (0 : ℝ) (phases (labels.symm particle)))) := by
    have continuous := certificate.admissible.continuousAt_of_not_collisionAt noCollision
    have limit : Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
        (𝓝 (certificate.trajectory 0)) := continuous.continuousWithinAt.tendsto
    simpa only [phases, labels.apply_symm_apply, Kinetic.freeTransport_zero,
      certificate.initial] using limit
  by_cases queryZero : query = 0
  · subst query
    have empty : regular.strictPastCollisionTimeFinset.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro time member
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ time from zero_le))
        ((regular.mem_strictPastCollisionTimeFinset).mp member).2
    refine ⟨[], empty.symm, sameClock_openGapGate epsilon 0 phases, ?_⟩
    change phases = definition73PhysicalLineClockMeasurableEquiv labels 0
      (certificate.trajectory 0)
    apply phases_eq_queryChart_of_reader labels 0 (certificate.trajectory 0) phases
    intro line
    simp only [certificate.initial, NNReal.coe_zero, Kinetic.freeTransport_zero, phases]
  have queryPositive : 0 < query :=
    lt_of_le_of_ne (show (0 : ℝ≥0) ≤ query from zero_le) (Ne.symm queryZero)
  by_cases empty : regular.strictPastCollisionCount = 0
  · have noCollision : ¬ CollisionAt epsilon certificate.trajectory 0 := by
      intro collision
      obtain ⟨index, _⟩ := regular.exists_strictPastCollisionTime_iff.mpr
        ⟨collision, queryPositive⟩
      have bound := index.isLt
      omega
    have interval := regular.collisionFreeInterval_strictPast_empty empty queryPositive
    obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
      labels phases interval (initialOutgoing noCollision)
    refine ⟨[], empty.symm, gap, ?_⟩
    exact phases_eq_queryChart_of_reader labels query (certificate.trajectory query)
      phases (reader query ⟨queryPositive, le_rfl⟩)
  · have positiveCount : 0 < regular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
    let first : Fin regular.strictPastCollisionCount := ⟨0, positiveCount⟩
    have firstData :
        (∀ line, certificate.trajectory (regular.strictPastCollisionTime first) (labels line) =
          Kinetic.freeTransport (regular.strictPastCollisionTime first : ℝ) (phases line)) ∧
        definition73ActualCollisionOpenGapGate epsilon 0
          (regular.strictPastCollisionTime first : ℝ) phases := by
      by_cases atZero : regular.strictPastCollisionTime first = 0
      · constructor
        · intro line
          simp only [atZero, certificate.initial, NNReal.coe_zero,
            Kinetic.freeTransport_zero, phases]
        · rw [atZero]
          exact sameClock_openGapGate epsilon 0 phases
      · have firstPositive : 0 < regular.strictPastCollisionTime first :=
          lt_of_le_of_ne (show (0 : ℝ≥0) ≤ regular.strictPastCollisionTime first from zero_le)
            (Ne.symm atZero)
        have noCollision : ¬ CollisionAt epsilon certificate.trajectory 0 := by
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
        obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
          labels phases interval (initialOutgoing noCollision)
        exact ⟨reader (regular.strictPastCollisionTime first) ⟨firstPositive, le_rfl⟩, gap⟩
    obtain ⟨pair, source, selected, outgoing⟩ := actualEvent_fullUpdate
      certificate labels phases (regular.strictPastCollisionTime_spec first).1 firstData.1
    let updated := definition73ActualCollisionBranch certificate.diameter_positive
      pair.1.1 pair.1.2 pair.2 phases
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    obtain ⟨word, length, admitted, output⟩ := strictPastSuffix_collisionWord
      certificate labels query regular (regular.strictPastCollisionCount - 1)
      first finish updated outgoing
    refine ⟨pair :: word, ?_, ?_, ?_⟩
    · change word.length + 1 = regular.strictPastCollisionCount
      omega
    · change phases ∈ (definition73ActualCollisionBranch certificate.diameter_positive
          pair.1.1 pair.1.2 pair.2).source ∧
        0 ≤ definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) ∧
        definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2) <
          (query : ℝ) ∧
        definition73ActualCollisionOpenGapGate epsilon 0
          (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2)) phases ∧
        definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
          (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2))
          (query : ℝ) updated
      rw [selected]
      exact ⟨source, (regular.strictPastCollisionTime first).coe_nonneg,
        NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2, firstData.2, admitted⟩
    · exact output

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
