module

public import Boltzmann.HardSphere.BareExtendedFiniteHistoryCollisionWord
public import Boltzmann.Molecule.ActualOpenGapHeadTimeMatching
public import Boltzmann.Molecule.ActualOpenGapTerminalWord

/-!
# Bare finite E-history word rigidity with explicit boundary exclusions

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1 and the
complete Appendix A proof of Proposition 4.5, printed pages 27, 35
and 186--188. The actual sorted strict-past collision times determine
the length and full output of EVERY admitted open-gap word.

The pointwise theorem retains two explicit boundary conditions: no
initial radius contact, and no pre-collisional pair in the actual full
outgoing configuration of any event through the query. Their AE
discharge is separate. They are not inferred from collision finiteness.

Between events the genuine free-flight law gives the complete incoming
reader and all-pair open gap. Head-time matching then gives an actual
E-collision for the candidate pair. Its own complete outgoing right limit
advances the induction, without assumed pair or output alignment.
Uniqueness of genuine right limits supplies the physical outgoing reader
needed at each lower endpoint. The query retains its incoming value.

No associated reduction, ordered-word uniqueness, disjoint branch source,
trajectory existence, Alexander input, selected-flow measurability or
integral identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Classical Filter Set Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

private theorem queryChart_eq_of_fullReader
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (time : ℝ≥0) (configuration : Configuration d M.lineCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line, configuration (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line)) :
    phases = definition73PhysicalLineClockMeasurableEquiv labels (time : ℝ) configuration := by
  funext line
  rw [definition73PhysicalLineClockMeasurableEquiv_apply, reader line,
    ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]

private theorem actualEvent_has_affineContact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {time : ℝ≥0} (event : CollisionAt epsilon certificate.trajectory time)
    (reader : ∀ line, certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line)) :
    ∃ (first second : M.Line), first ≠ second ∧
      (time : ℝ) ∈ definition73IncomingTimes
        ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
      ‖(phases first).1 - (phases second).1 +
        (time : ℝ) • ((phases first).2 - (phases second).2)‖ = epsilon := by
  obtain ⟨first, second, normal, collision⟩ := event
  let left := labels.symm first
  let right := labels.symm second
  have different : left ≠ right :=
    fun equal => collision.discontinuities.distinct (labels.symm.injective equal)
  have collision' : CollisionAtPair epsilon certificate.trajectory time
      (labels left) (labels right) normal := by
    simpa only [left, right, labels.apply_symm_apply] using collision
  let bridge := Definition715PhysicalAffineContactBridge.ofCollisionAtPair
    (z := (phases left, phases right)) certificate.diameter_positive
    certificate.admissible collision' (reader left) (reader right)
  exact ⟨left, right, different, bridge.time_mem_definition73IncomingTimes,
    bridge.separationNorm_eq_diameter⟩

private theorem matchedHead_actualOutgoing
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {time : ℝ≥0}
    (reader : ∀ line, certificate.trajectory time (labels line) =
      Kinetic.freeTransport (time : ℝ) (phases line))
    (head : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (member : (phases head.1.1, phases head.1.2) ∈
      definition73StrictIncomingContactDomain epsilon)
    (selected : definition73ActualCollisionContactTime epsilon
      (phases head.1.1, phases head.1.2) = (time : ℝ)) :
    Tendsto certificate.trajectory (𝓝[Ioi time] time)
      (𝓝 (fun particle => Kinetic.freeTransport (time : ℝ)
        (definition73ActualCollisionBranch certificate.diameter_positive
          head.1.1 head.1.2 head.2 phases (labels.symm particle)))) := by
  have contact := definition73ActualCollisionContactTime_spec epsilon
    (z := (phases head.1.1, phases head.1.2)) member
  rw [selected] at contact
  have physical : PrecollisionalAt epsilon certificate.trajectory time
      (labels head.1.1) (labels head.1.2)
      (definition73ContactNormal epsilon
        ((time : ℝ), (phases head.1.1, phases head.1.2))) := by
    refine ⟨fun equal => head.2 (labels.injective equal), ?_⟩
    rw [reader head.1.1, reader head.1.2]
    exact precollisionalAtNormal_freeTransport_of_strictIncomingContact
      certificate.diameter_positive (phases head.1.1, phases head.1.2)
      (time : ℝ) contact.1 contact.2
  obtain ⟨normal, collision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional time physical.1).mpr
      ⟨_, physical⟩
  have outgoing := (actualCollision_selectedTime_and_twoLineUpdate_rightGerm
    certificate.diameter_positive certificate.admissible labels phases collision reader).2.2
  apply tendsto_pi_nhds.mpr
  intro particle
  simpa only [labels.apply_symm_apply, definition73ActualCollisionBranch_apply] using
    (tendsto_pi_nhds.mp outgoing) (labels.symm particle)

private theorem noLowerContact_of_actualOutgoing
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {time : ℝ≥0} (event : CollisionAt epsilon certificate.trajectory time)
    (outgoing : Tendsto certificate.trajectory (𝓝[Ioi time] time)
      (𝓝 (fun particle => Kinetic.freeTransport (time : ℝ) (phases (labels.symm particle)))))
    (noPost : ∀ (first second : Fin M.lineCount) (normal : Velocity d),
      CollisionAtPair epsilon certificate.trajectory time first second normal →
      ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
        ¬ PrecollisionalAtNormal epsilon
          (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
          (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
          candidateNormal) :
    ∀ left right : M.Line, left ≠ right →
      ¬ ((time : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (time : ℝ) • ((phases left).2 - (phases right).2)‖ = epsilon) := by
  obtain ⟨first, second, normal, collision⟩ := event
  have actual := tendsto_nhds_unique outgoing
    (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
  have reader (line : M.Line) : Kinetic.freeTransport (time : ℝ) (phases line) =
      configurationCollisionUpdate (certificate.trajectory time) first second normal (labels line) := by
    simpa only [labels.symm_apply_apply] using congrFun actual (labels line)
  intro left right different contact
  have physical := precollisionalAtNormal_freeTransport_of_strictIncomingContact
    certificate.diameter_positive (phases left, phases right) (time : ℝ) contact.1 contact.2
  rw [reader left, reader right] at physical
  exact noPost first second normal collision (labels left) (labels right)
    (fun equal => different (labels.injective equal)) _ physical

private theorem strictPastSuffix_word_rigidity
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (noOutgoing : ∀ (time : ℝ≥0), time ≤ query →
      ∀ (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
          ¬ PrecollisionalAtNormal epsilon
            (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
            (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
            candidateNormal)
    (remaining : ℕ) :
    ∀ (index : Fin regular.strictPastCollisionCount)
      (_finish : index.val + 1 + remaining = regular.strictPastCollisionCount)
      (phases : Definition73LinePhaseConfiguration d M)
      (_outgoing : Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport
          (regular.strictPastCollisionTime index : ℝ) (phases (labels.symm particle)))))
      (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}),
      definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
        (regular.strictPastCollisionTime index : ℝ) (query : ℝ) phases →
      word.length = remaining ∧
        definition73ActualCollisionWordBranch certificate.diameter_positive word phases =
          definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
            (certificate.trajectory query) := by
  induction remaining with
  | zero =>
      intro index finish phases outgoing word admitted
      have isLast : index.val + 1 = regular.strictPastCollisionCount := by omega
      have interval := regular.collisionFreeInterval_strictPast_terminal index isLast
      obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
        labels phases interval outgoing
      have noLower := noLowerContact_of_actualOutgoing certificate labels phases
        (regular.strictPastCollisionTime_spec index).1 outgoing
        (noOutgoing _ (regular.strictPastCollisionTime_spec index).2.le)
      have empty := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
        certificate.diameter_positive phases (regular.strictPastCollisionTime index : ℝ)
        (query : ℝ) gap noLower word admitted
      subst word
      refine ⟨rfl, ?_⟩
      exact queryChart_eq_of_fullReader labels query (certificate.trajectory query) phases
        (reader query ⟨interval.1, le_rfl⟩)
  | succ remaining ih =>
      intro index finish phases outgoing word admitted
      have nextBound : index.val + 1 < regular.strictPastCollisionCount := by omega
      let next : Fin regular.strictPastCollisionCount := ⟨index.val + 1, nextBound⟩
      have nextFinish : next.val + 1 + remaining = regular.strictPastCollisionCount := by
        dsimp only [next]
        omega
      have interval := regular.collisionFreeInterval_strictPast_adjacent index next rfl
      obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
        labels phases interval outgoing
      have incoming := reader (regular.strictPastCollisionTime next) ⟨interval.1, le_rfl⟩
      obtain ⟨first, second, different, strict, radius⟩ := actualEvent_has_affineContact
        certificate labels phases (regular.strictPastCollisionTime_spec next).1 incoming
      have noLower := noLowerContact_of_actualOutgoing certificate labels phases
        (regular.strictPastCollisionTime_spec index).1 outgoing
        (noOutgoing _ (regular.strictPastCollisionTime_spec index).2.le)
      obtain ⟨head, tail, rfl, selected⟩ :=
        definition73ActualCollisionWordOpenGapGate_head_time_eq certificate.diameter_positive phases
          (regular.strictPastCollisionTime index : ℝ) (regular.strictPastCollisionTime next : ℝ)
          (query : ℝ) (NNReal.coe_lt_coe.mpr interval.1)
          (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec next).2)
          first second different strict radius gap noLower word admitted
      have nextOutgoing := matchedHead_actualOutgoing certificate labels phases incoming
        head admitted.1 selected
      have tailAdmitted := admitted.2.2.2.2
      rw [selected] at tailAdmitted
      obtain ⟨length, output⟩ := ih next nextFinish
        (definition73ActualCollisionBranch certificate.diameter_positive
          head.1.1 head.1.2 head.2 phases) nextOutgoing tail tailAdmitted
      refine ⟨?_, output⟩
      simpa only [List.length_cons] using congrArg Nat.succ length

/-- Every admitted word has the actual strict-past event length and the
actual full query output, under explicit initial and outgoing boundary
exclusions. No pair orientation or word-code uniqueness is asserted. -/
theorem openGapWord_length_and_output_of_boundaryExclusion
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (query : ℝ≥0)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (noInitialContact : ∀ (first second : Fin M.lineCount), first ≠ second →
      dist (initial first).1 (initial second).1 ≠ epsilon)
    (noOutgoing : ∀ (time : ℝ≥0), time ≤ query →
      ∀ (first second : Fin M.lineCount) (normal : Velocity d),
        CollisionAtPair epsilon certificate.trajectory time first second normal →
        ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
          ¬ PrecollisionalAtNormal epsilon
            (configurationCollisionUpdate (certificate.trajectory time) first second normal left)
            (configurationCollisionUpdate (certificate.trajectory time) first second normal right)
            candidateNormal)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (admitted : definition73ActualCollisionWordOpenGapGate certificate.diameter_positive word
      0 (query : ℝ) (fun line => initial (labels line))) :
    word.length = regular.strictPastCollisionTimeFinset.card ∧
      definition73ActualCollisionWordBranch certificate.diameter_positive word
          (fun line => initial (labels line)) =
        definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
          (certificate.trajectory query) := by
  let phases : Definition73LinePhaseConfiguration d M := fun line => initial (labels line)
  have noCollision : ¬ CollisionAt epsilon certificate.trajectory 0 := by
    rintro ⟨first, second, normal, collision⟩
    have contact := contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1
    rw [certificate.initial] at contact
    exact noInitialContact first second collision.discontinuities.distinct contact
  have noLower : ∀ left right : M.Line, left ≠ right →
      ¬ ((0 : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (0 : ℝ) • ((phases left).2 - (phases right).2)‖ = epsilon) := by
    intro left right different contact
    apply noInitialContact (labels left) (labels right)
      (fun equal => different (labels.injective equal))
    simpa only [phases, zero_smul, add_zero, dist_eq_norm] using contact.2
  have initialOutgoing : Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
      (𝓝 (fun particle => Kinetic.freeTransport (0 : ℝ) (phases (labels.symm particle)))) := by
    have continuous := certificate.admissible.continuousAt_of_not_collisionAt noCollision
    have limit : Tendsto certificate.trajectory (𝓝[Ioi 0] 0)
        (𝓝 (certificate.trajectory 0)) := continuous.continuousWithinAt.tendsto
    simpa only [phases, labels.apply_symm_apply, Kinetic.freeTransport_zero,
      certificate.initial] using limit
  by_cases queryZero : query = 0
  · subst query
    have gap : definition73ActualCollisionOpenGapGate epsilon 0 0 phases := by
      intro first second different member inside
      exact (not_lt_of_ge inside.1.le) inside.2
    have empty := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
      certificate.diameter_positive phases 0 0 gap noLower word admitted
    subst word
    have countZero : regular.strictPastCollisionTimeFinset.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro time member
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ time from zero_le))
        ((regular.mem_strictPastCollisionTimeFinset).mp member).2
    refine ⟨countZero.symm, ?_⟩
    apply queryChart_eq_of_fullReader labels 0 (certificate.trajectory 0) phases
    intro line
    simp only [certificate.initial, NNReal.coe_zero, Kinetic.freeTransport_zero, phases]
  have queryPositive : 0 < query :=
    lt_of_le_of_ne (show (0 : ℝ≥0) ≤ query from zero_le) (Ne.symm queryZero)
  by_cases empty : regular.strictPastCollisionCount = 0
  · have interval := regular.collisionFreeInterval_strictPast_empty empty queryPositive
    obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
      labels phases interval initialOutgoing
    have wordEmpty := definition73ActualCollisionWordOpenGapGate_eq_nil_of_no_contact
      certificate.diameter_positive phases 0 (query : ℝ) gap noLower word admitted
    subst word
    refine ⟨empty.symm, ?_⟩
    exact queryChart_eq_of_fullReader labels query (certificate.trajectory query) phases
      (reader query ⟨queryPositive, le_rfl⟩)
  · have positiveCount : 0 < regular.strictPastCollisionCount := Nat.pos_of_ne_zero empty
    let first : Fin regular.strictPastCollisionCount := ⟨0, positiveCount⟩
    have firstPositive : 0 < regular.strictPastCollisionTime first := by
      apply lt_of_le_of_ne (show (0 : ℝ≥0) ≤ regular.strictPastCollisionTime first from zero_le)
      intro equal
      apply noCollision
      simpa only [← equal] using (regular.strictPastCollisionTime_spec first).1
    have interval := regular.collisionFreeInterval_strictPast_initial first rfl firstPositive
    obtain ⟨reader, gap⟩ := certificate.actualOpenGapGate_and_reader_of_outgoing
      labels phases interval initialOutgoing
    have incoming := reader (regular.strictPastCollisionTime first) ⟨firstPositive, le_rfl⟩
    obtain ⟨left, right, different, strict, radius⟩ := actualEvent_has_affineContact
      certificate labels phases (regular.strictPastCollisionTime_spec first).1 incoming
    obtain ⟨head, tail, rfl, selected⟩ :=
      definition73ActualCollisionWordOpenGapGate_head_time_eq certificate.diameter_positive phases
        0 (regular.strictPastCollisionTime first : ℝ) (query : ℝ)
        (NNReal.coe_lt_coe.mpr firstPositive)
        (NNReal.coe_lt_coe.mpr (regular.strictPastCollisionTime_spec first).2)
        left right different strict radius gap noLower word admitted
    have outgoing := matchedHead_actualOutgoing certificate labels phases incoming
      head admitted.1 selected
    have tailAdmitted := admitted.2.2.2.2
    rw [selected] at tailAdmitted
    have finish : first.val + 1 + (regular.strictPastCollisionCount - 1) =
        regular.strictPastCollisionCount := by
      dsimp only [first]
      omega
    obtain ⟨length, output⟩ := strictPastSuffix_word_rigidity
      certificate labels query regular noOutgoing (regular.strictPastCollisionCount - 1)
      first finish (definition73ActualCollisionBranch certificate.diameter_positive
        head.1.1 head.1.2 head.2 phases) outgoing tail tailAdmitted
    refine ⟨?_, output⟩
    change tail.length + 1 = regular.strictPastCollisionCount
    omega

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
