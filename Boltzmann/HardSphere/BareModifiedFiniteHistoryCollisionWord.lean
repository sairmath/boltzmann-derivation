module

public import Boltzmann.HardSphere.ActualCollisionFullOutgoingState
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader
public import Boltzmann.HardSphere.RegularTrajectoryStrictPastCollisionEnumeration
public import Boltzmann.Molecule.ActualCollisionWordBranch
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage

/-!
# Actual unrestricted collision-word coverage for any finite modified history

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 3.15,
Definition 4.3, Proposition 4.5 and its complete Appendix A proof,
printed pages 27, 29--30, 35 and 186--188. A supplied modified-dynamics
certificate with finite actual collision history through a fixed query
has a genuine finite collision word on the original line carrier.

Only ACTUAL collision times are processed. Between them, the arbitrary
governing property's certified free-flight equation derives the full
incoming state; each actual collision derives the literal two-line update
and full outgoing right limit. No E-specific contact-trigger converse or
all-pair open-gap gate is used. Ignored pre-collisions are not promoted to
events. The word source is the UNRESTRICTED genuine contact-word source.

Its length is exactly the strict-past collision count. A collision at zero
is included for a positive query; a collision at the query is excluded,
preserving the incoming path value. No associated reduction, Alexander
input, quantitative collision bound, governing-rule measurability,
trajectory existence, word-source converse, or flow partition is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Classical Filter Set Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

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

private theorem interval_reader_of_outgoing
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {a b : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (outgoingLimit : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases (labels.symm particle))))) :
    ∀ query ∈ Ioc a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line) := by
  intro query inside line
  have full := certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
    interval outgoingLimit inside
  rw [full]
  simp only [labels.symm_apply_apply, ← Kinetic.freeTransport_add, sub_add_cancel]

private theorem actualEvent_fullUpdate
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {time : ℝ≥0} (event : Boltzmann.HardSphere.CollisionAt epsilon certificate.trajectory time)
    (reader : ∀ line, certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line)) :
    ∃ pair : {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      phases ∈ (definition73ActualCollisionBranch certificate.diameter_positive
        pair.1.1 pair.1.2 pair.2).source ∧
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
  obtain ⟨domain, _selected, outgoing⟩ :=
    actualCollision_selectedTime_and_twoLineUpdate_rightGerm
      certificate.diameter_positive certificate.admissible labels phases collision' reader
  refine ⟨⟨(left, right), different⟩, domain, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro particle
  have coordinate := (tendsto_pi_nhds.mp outgoing) (labels.symm particle)
  simpa only [labels.apply_symm_apply, definition73ActualCollisionBranch_apply] using coordinate

private theorem strictPastSuffix_collisionWord
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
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
        phases ∈ (definition73ActualCollisionWordBranch certificate.diameter_positive word).source ∧
        definition73ActualCollisionWordBranch certificate.diameter_positive word phases =
          definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
            (certificate.trajectory query) := by
  induction remaining with
  | zero =>
      intro index finish phases outgoing
      have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
      have interval := regular.collisionFreeInterval_strictPast_terminal index isLast
      have reader := interval_reader_of_outgoing certificate labels phases interval outgoing
      refine ⟨[], rfl, Set.mem_univ _, ?_⟩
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
      have reader := interval_reader_of_outgoing certificate labels phases interval outgoing
      obtain ⟨pair, source, nextOutgoing⟩ := actualEvent_fullUpdate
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
          updated ∈ (definition73ActualCollisionWordBranch certificate.diameter_positive word).source
        exact ⟨source, admitted⟩
      · exact output

/-- A finite actual history for ANY governing property gives a genuine
UNRESTRICTED word with the exact strict-past collision count and physical
query output. No rule is imposed on contacts that the certificate ignores. -/
theorem physicalQuery_unrestrictedCollisionWord_of_regularTrajectoryOn
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      word.length = regular.strictPastCollisionTimeFinset.card ∧
      (fun line => initial (labels line)) ∈
        (definition73ActualCollisionWordBranch certificate.diameter_positive word).source ∧
      definition73ActualCollisionWordBranch certificate.diameter_positive word
          (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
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
  by_cases queryZero : query = 0
  · subst query
    have empty : regular.strictPastCollisionTimeFinset.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro time member
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ time from zero_le))
        ((regular.mem_strictPastCollisionTimeFinset).mp member).2
    refine ⟨[], empty.symm, Set.mem_univ _, ?_⟩
    change phases = definition73PhysicalLineClockMeasurableEquiv labels 0
      (certificate.trajectory 0)
    apply phases_eq_queryChart_of_reader labels 0 (certificate.trajectory 0) phases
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
    have reader := interval_reader_of_outgoing certificate labels phases interval
      (initialOutgoing noCollision)
    refine ⟨[], empty.symm, Set.mem_univ _, ?_⟩
    exact phases_eq_queryChart_of_reader labels query (certificate.trajectory query)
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
        have reader := interval_reader_of_outgoing certificate labels phases interval
          (initialOutgoing noCollision)
        exact reader (regular.strictPastCollisionTime first) ⟨firstPositive, le_rfl⟩
    obtain ⟨pair, source, outgoing⟩ := actualEvent_fullUpdate
      certificate labels phases (regular.strictPastCollisionTime_spec first).1 firstReader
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
        updated ∈ (definition73ActualCollisionWordBranch certificate.diameter_positive word).source
      exact ⟨source, admitted⟩
    · exact output

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
