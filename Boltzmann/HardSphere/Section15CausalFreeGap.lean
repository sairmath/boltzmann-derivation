module

public import Boltzmann.HardSphere.Section15CausalCollisionCaps
public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader
public import Boltzmann.HardSphere.ExtendedReductionFrontierContactExclusion

/-!
# Enabled physical pairs have no unlisted contact in an actual causal gap

Source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7, 3.15
and 4.3, and Appendix A, printed pages 27, 29--30, 35 and 187--188.
The SAME actual trajectory has an unchanged strictly-past collision WORD
throughout `(a,b]` when `(a,b)` is collision-free. Histories themselves
are not equated: their position values genuinely move. The causal guard
is constant because it reads that unchanged exact word, with original
particle labels and repeated event identities intact.

Only ENABLED pairs are excluded. A genuine physical pre-collision of
such a pair in the open gap would be a collision by the supplied original
certificate. Exact affine readers transfer this to strict contact of the
original phases; a final theorem derives these readers from a genuine
outgoing right limit and the existing integrated free-flight law.

Events at a and b are permitted: the former is already in every positive
gap prefix, while the latter is not yet in its own strict-past prefix.
No reader at a is claimed. The finite regular horizon is supplied, not
inferred from bare admissibility or specialized from an AE theorem.
No global realization, old layered oracle or physical error identity is
assumed or constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Filter Set
open scoped NNReal Topology
noncomputable section

/-- No original event in `[a,b)` makes the exact strict words equal.
The half-open interval is essential: an event at a enters the later word. -/
theorem RegularTrajectoryOn.section15_strictHistory_eq_of_no_between
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {a b : ℝ≥0}
    (earlier : RegularTrajectoryOn epsilon gamma a)
    (later : RegularTrajectoryOn epsilon gamma b) (ordered : a ≤ b)
    (noBetween : ∀ time, a ≤ time → time < b → ¬ CollisionAt epsilon gamma time) :
    earlier.strictPastCollisionOrderedPairs = later.strictPastCollisionOrderedPairs := by
  have sets : earlier.strictPastCollisionTimeFinset = later.strictPastCollisionTimeFinset := by
    ext time
    rw [earlier.mem_strictPastCollisionTimeFinset, later.mem_strictPastCollisionTimeFinset]
    constructor
    · exact fun member => ⟨member.1, lt_of_lt_of_le member.2 ordered⟩
    · intro member
      refine ⟨member.1, ?_⟩
      by_contra notBefore
      exact noBetween time (le_of_not_gt notBefore) member.2 member.1
  have count : earlier.strictPastCollisionCount = later.strictPastCollisionCount :=
    congrArg Finset.card sets
  rw [earlier.strictPastCollisionOrderedPairs_eq_take_of_le later ordered, count,
    ← later.strictPastCollisionOrderedPairs_length, List.take_length]

/-- Every two query times in `(a,b]` have precisely the same strict word.
The endpoints may themselves be actual collisions. -/
theorem RegularTrajectoryOn.section15_strictHistory_eq_on_free_gap
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {a b : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma b)
    (interval : CollisionFreeInterval epsilon gamma a b)
    {first second : ℝ≥0} (firstIn : first ∈ Ioc a b) (secondIn : second ∈ Ioc a b) :
    (regular.mono firstIn.2).strictPastCollisionOrderedPairs =
      (regular.mono secondIn.2).strictPastCollisionOrderedPairs := by
  have orderedCase (left right : ℝ≥0) (leftIn : left ∈ Ioc a b)
      (rightIn : right ∈ Ioc a b) (ordered : left ≤ right) :
      (regular.mono leftIn.2).strictPastCollisionOrderedPairs =
        (regular.mono rightIn.2).strictPastCollisionOrderedPairs := by
    apply (regular.mono leftIn.2).section15_strictHistory_eq_of_no_between
      (regular.mono rightIn.2) ordered
    intro time after before collision
    exact Set.disjoint_left.mp interval.2
      ⟨lt_of_lt_of_le leftIn.1 after, lt_of_lt_of_le before rightIn.2⟩ collision
  rcases le_total first second with ordered | ordered
  · exact orderedCase first second firstIn secondIn ordered
  · exact (orderedCase second first secondIn firstIn ordered).symm

/-- The Boolean guard agrees across a free gap because the literal words
agree, not because the two moving physical histories are equal. -/
theorem section15CausalHistoryGoverning_eq_on_free_gap
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {a b : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma b)
    (interval : CollisionFreeInterval epsilon gamma a b)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    {first second : ℝ≥0} (firstIn : first ∈ Ioc a b) (secondIn : second ∈ Ioc a b)
    (pair : DistinctParticlePair N) :
    section15CausalHistoryGoverning reading Lambda Gamma first
        (admissibleHistoryOfTrajectory gamma regular.admissible first) pair =
      section15CausalHistoryGoverning reading Lambda Gamma second
        (admissibleHistoryOfTrajectory gamma regular.admissible second) pair := by
  apply Bool.eq_iff_iff.mpr
  rw [section15CausalHistoryGoverning_actual_iff (regular.mono firstIn.2),
    section15CausalHistoryGoverning_actual_iff (regular.mono secondIn.2)]
  unfold RegularTrajectoryOn.section15FiniteHistoryPairGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro left right
  change Section15UnlayeredGraphGate
      (orderedPhysicalCollisionWordGraph (regular.mono firstIn.2).strictPastCollisionOrderedPairs)
      reading Lambda Gamma left right ↔
    Section15UnlayeredGraphGate
      (orderedPhysicalCollisionWordGraph (regular.mono secondIn.2).strictPastCollisionOrderedPairs)
      reading Lambda Gamma left right
  rw [regular.section15_strictHistory_eq_on_free_gap interval firstIn secondIn]

/-- An enabled pair has no physical pre-collision at an unlisted time.
The gate is read on the unchanged actual word at the right endpoint. -/
theorem ModifiedDynamicsCertificate.section15_causal_no_precollision_in_gap
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (first second : Fin N) (different : first ≠ second)
    (gate : regular.section15FiniteHistoryGate reading Lambda Gamma first second)
    {query : ℝ≥0} (inside : query ∈ Ioo a b) (normal : Velocity d) :
    ¬ PrecollisionalAt epsilon certificate.trajectory query first second normal := by
  intro precollision
  have enabledAtEnd : section15CausalHistoryGoverning reading Lambda Gamma b
      (certificate.history b) (distinctParticlePair first second different) = true :=
    (section15CausalHistoryGoverning_actual_iff regular reading Lambda Gamma _).mpr
      ((regular.section15FiniteHistoryPairGate_mk reading Lambda Gamma
        first second different).mpr gate)
  have enabled : section15CausalHistoryGoverning reading Lambda Gamma query
      (certificate.history query) (distinctParticlePair first second different) = true := by
    exact (section15CausalHistoryGoverning_eq_on_free_gap regular interval reading Lambda Gamma
      (show query ∈ Ioc a b from ⟨inside.1, inside.2.le⟩)
      (show b ∈ Ioc a b from ⟨interval.1, le_rfl⟩)
      (distinctParticlePair first second different)).trans enabledAtEnd
  obtain ⟨actualNormal, collision⟩ :=
    (certificate.exists_collisionAtPair_iff query different).mpr
      ⟨⟨normal, precollision⟩, enabled⟩
  exact Set.disjoint_left.mp interval.2 inside ⟨first, second, actualNormal, collision⟩

/-- Exact physical affine readers exclude every STRICT radius contact of
an enabled pair, retaining the original real clock and all phase coordinates. -/
theorem ModifiedDynamicsCertificate.section15_causal_no_strictContact_of_gap_reader
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Configuration d N)
    (reader : ∀ query ∈ Ioo a b, ∀ particle,
      certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (phases particle))
    (first second : Fin N) (different : first ≠ second)
    (gate : regular.section15FiniteHistoryGate reading Lambda Gamma first second)
    (time : ℝ) (lower : (a : ℝ) < time) (upper : time < (b : ℝ)) :
    ¬ (time ∈ definition73IncomingTimes
        ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
      ‖(phases first).1 - (phases second).1 +
        time • ((phases first).2 - (phases second).2)‖ = epsilon) := by
  intro contact
  let query : ℝ≥0 := ⟨time, a.coe_nonneg.trans lower.le⟩
  have inside : query ∈ Ioo a b := ⟨NNReal.coe_lt_coe.mp lower, NNReal.coe_lt_coe.mp upper⟩
  apply certificate.section15_causal_no_precollision_in_gap reading Lambda Gamma regular interval
    first second different gate inside
    (definition73ContactNormal epsilon (time, (phases first, phases second)))
  refine ⟨different, ?_⟩
  rw [reader query inside first, reader query inside second]
  exact precollisionalAtNormal_freeTransport_of_strictIncomingContact
    certificate.diameter_positive (phases first, phases second) time contact.1 contact.2

/-- The existing integrated free-flight theorem DERIVES the interval
reader from a genuine outgoing limit. No affine agreement is assumed. -/
theorem ModifiedDynamicsCertificate.section15_causal_gap_reader_and_no_strictContact
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Configuration d N)
    (outgoingLimit : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases particle)))) :
    (∀ query ∈ Ioc a b, ∀ particle,
      certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (phases particle)) ∧
    (∀ first second : Fin N, first ≠ second →
      regular.section15FiniteHistoryGate reading Lambda Gamma first second →
      ∀ time : ℝ, (a : ℝ) < time → time < (b : ℝ) →
        ¬ (time ∈ definition73IncomingTimes
            ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
          ‖(phases first).1 - (phases second).1 +
            time • ((phases first).2 - (phases second).2)‖ = epsilon)) := by
  have reader : ∀ query ∈ Ioc a b, ∀ particle,
      certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (phases particle) := by
    intro query inside particle
    rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
      interval outgoingLimit inside]
    dsimp only
    rw [← Kinetic.freeTransport_add, sub_add_cancel]
  refine ⟨reader, ?_⟩
  intro first second different gate time lower upper
  exact certificate.section15_causal_no_strictContact_of_gap_reader reading Lambda Gamma
    regular interval phases (fun query inside => reader query ⟨inside.1, inside.2.le⟩)
    first second different gate time lower upper

end
end Boltzmann.HardSphere
