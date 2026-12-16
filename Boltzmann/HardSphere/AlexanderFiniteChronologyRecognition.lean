module

public import Boltzmann.HardSphere.AlexanderFiniteChronologyWord
public import Boltzmann.HardSphere.AlexanderOriginalChronologyRecognition
public import Boltzmann.HardSphere.BFKOriginalLocalFiniteness
public import Boltzmann.HardSphere.BFKRealTimeCollisionBound
public import Mathlib.Data.Finset.Max

/-!
# Exact local recognition and endpoint scope of finite chronology words

These draft lemmas derive geometric zero/one cells from an actual original
trajectory. The isolated-collision lemma does not take left/right gaps,
endpoint freeness, local finiteness, or chronology membership as premises:
the literal original laws supply both genuine gaps. It retains a necessary
local unordered-pair uniqueness hypothesis, which is available on a
source-proved nonsimultaneous trajectory but not on the entire ordinary
matching locus.

The initial-separation theorem records a precise obstruction to an
overstated cover theorem: every nonempty zero/one word excludes an active
contact at its input, including a zero-duration free block. Passing to the
collision quotient does not remove that obstruction because gluing fixes
all positions. This file does not claim finite-window openness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- Every literal primitive chronology block starts with all distinct
particle pairs strictly separated. The selected one-collision time is
strictly positive, so its contact does not occur at the initial endpoint. -/
theorem OriginalChronologyBlock.strictlySeparated_initial
    {d N : ℕ} {ε : ℝ} (block : OriginalChronologyBlock N)
    {Z : Boltzmann.Configuration d N} (member : Z ∈ block.domain ε)
    (i j : Fin N) (distinct : i ≠ j) : ε < dist (Z i).1 (Z j).1 := by
  cases block with
  | freeFlight T =>
      simpa only [NNReal.coe_zero, configurationFreeTransport, freeTransport_zero] using
        member 0 ⟨le_rfl, zero_le⟩ i j distinct
  | oneCollision T k l =>
      have positive : 0 < oneCollisionTime ε k l Z := member.2.2.2.1.2.2.1
      simpa only [configurationFreeTransport, freeTransport_zero] using
        oneCollisionChronologyDomain_separated_incoming member (s := 0)
          le_rfl positive i j distinct

/-- A nonempty word can never start at an active contact. This is a
necessary domain condition, not a removable technical premise in a
future finite-window cover theorem. -/
theorem originalChronologyWordDomain_strictlySeparated_initial
    {d N : ℕ} {ε : ℝ} {word : List (OriginalChronologyBlock N)}
    {Z : Boltzmann.Configuration d N} (nonempty : word ≠ [])
    (member : Z ∈ originalChronologyWordDomain ε word)
    (i j : Fin N) (distinct : i ≠ j) : ε < dist (Z i).1 (Z j).1 := by
  cases word with
  | nil => exact False.elim (nonempty rfl)
  | cons block word => exact block.strictlySeparated_initial member.1 i j distinct

/-- An actual active contact prevents membership in every nonempty
zero/one word. The empty word only has duration zero and cannot replace a
positive-horizon trajectory. -/
theorem not_mem_originalChronologyWordDomain_of_activeContact
    {d N : ℕ} {ε : ℝ} {word : List (OriginalChronologyBlock N)}
    {Z : Boltzmann.Configuration d N} {i j : Fin N}
    (nonempty : word ≠ []) (active : ActiveContact ε Z i j) :
    Z ∉ originalChronologyWordDomain ε word := by
  intro member
  exact (ne_of_gt (originalChronologyWordDomain_strictlySeparated_initial
    nonempty member i j active.1)) active.2

/-- An actual original path without events on a closed finite interval
belongs to the literal zero-collision cell when restarted at its left
endpoint. The endpoint values are included, and the zero-length case is
handled without manufacturing a nonempty gap. -/
theorem OriginalHardSphereTrajectory.mem_zeroChronology_of_noCollision_on_Icc
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a b : ℝ≥0} (hab : a ≤ b)
    (noCollision : ∀ t ∈ Icc a b, ¬ OriginalCollisionAt ε γ t) :
    γ a ∈ originalZeroCollisionChronologyDomain d N ε (b - a) := by
  have separated (t : ℝ≥0) (ht : t ∈ Icc a b) (i j : Fin N) (distinct : i ≠ j) :
      ε < dist (γ t i).1 (γ t j).1 := by
    have noContact : dist (γ t i).1 (γ t j).1 ≠ ε := by
      intro contact
      obtain ⟨ω, actual⟩ :=
        (original.exists_originalCollisionAtPair_iff_dist_eq hε).2 ⟨distinct, contact⟩
      exact noCollision t ht ⟨i, j, ω, actual⟩
    exact lt_of_le_of_ne (original.remainsNonoverlapping t i j distinct) noContact.symm
  rcases eq_or_lt_of_le hab with rfl | hab
  · rw [tsub_self]
    exact mem_originalZeroCollisionChronologyDomain_zero_iff.2
      (separated a ⟨le_rfl, le_rfl⟩)
  · have gap : OriginalCollisionFreeInterval ε γ a b := by
      refine ⟨hab, Set.disjoint_left.mpr ?_⟩
      intro t ht actual
      exact noCollision t ⟨ht.1.le, ht.2.le⟩ actual
    have affine := original.configurationAffine_on_Icc_of_collisionFree gap
      (noCollision a ⟨le_rfl, hab.le⟩)
    intro t ht i j distinct
    have bounds : a + t ∈ Icc a b :=
      ⟨le_add_of_nonneg_right zero_le, add_le_of_le_tsub_left_of_le hab.le ht.2⟩
    have phase : γ (a + t) = configurationFreeTransport (t : ℝ) (γ a) := by
      simpa only [NNReal.coe_add, add_sub_cancel_left] using affine (a + t) bounds
    rw [← phase]
    exact separated (a + t) bounds i j distinct

/-- Around a positive actual collision with one unordered pair, every
prescribed surrounding time interval contains a genuine one-collision
chronology block. Both free endpoints and both event-free open gaps are
derived from the literal original laws. The selected event remains at its
incoming phase value, strictly inside the block. -/
theorem OriginalHardSphereTrajectory.exists_oneChronology_around_collision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {L c R : ℝ≥0} (left : L < c) (right : c < R)
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : OriginalCollisionAtPair ε γ c i j ω)
    (uniquePair : ∀ k l : Fin N, ∀ η : Boltzmann.Velocity d,
      OriginalCollisionAtPair ε γ c k l η →
        (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    ∃ a b : ℝ≥0, L < a ∧ a < c ∧ c < b ∧ b < R ∧
      ¬ OriginalCollisionAt ε γ a ∧ ¬ OriginalCollisionAt ε γ b ∧
      γ a ∈ oneCollisionChronologyDomain ε ((b : ℝ) - a) i j := by
  have positive : 0 < c := (zero_le.trans_lt left)
  obtain ⟨u, huc, before⟩ := original.exists_contactFree_left_interval hε positive
  obtain ⟨v, hcv, after⟩ := original.exists_contactFree_right_interval hε c
  obtain ⟨a, ha, hac⟩ := exists_between (max_lt left huc)
  obtain ⟨b, hcb, hb⟩ := exists_between (lt_min right hcv)
  have hLa : L < a := (le_max_left L u).trans_lt ha
  have hua : u < a := (le_max_right L u).trans_lt ha
  have hbR : b < R := hb.trans_le (min_le_left R v)
  have hbv : b < v := hb.trans_le (min_le_right R v)
  have leftFree : ¬ OriginalCollisionAt ε γ a := by
    rintro ⟨k, l, η, actual⟩
    exact before a ⟨hua, hac⟩ k l (contactAtNormal_dist hε.le actual.contact)
  have rightFree : ¬ OriginalCollisionAt ε γ b := by
    rintro ⟨k, l, η, actual⟩
    exact after b ⟨hcb, hbv.le⟩ k l (contactAtNormal_dist hε.le actual.contact)
  have leftGap : OriginalCollisionFreeInterval ε γ a c := by
    refine ⟨hac, Set.disjoint_left.mpr ?_⟩
    intro t ht actual
    obtain ⟨k, l, η, event⟩ := actual
    exact before t ⟨hua.trans ht.1, ht.2⟩ k l
      (contactAtNormal_dist hε.le event.contact)
  have rightGap : OriginalCollisionFreeInterval ε γ c b := by
    refine ⟨hcb, Set.disjoint_left.mpr ?_⟩
    intro t ht actual
    obtain ⟨k, l, η, event⟩ := actual
    exact after t ⟨ht.1, ht.2.le.trans hbv.le⟩ k l
      (contactAtNormal_dist hε.le event.contact)
  exact ⟨a, b, hLa, hac, hcb, hbR, leftFree, rightFree,
    original.mem_oneCollisionChronologyDomain_of_isolated_collision hε leftGap rightGap
      collision leftFree rightFree uniquePair⟩

private theorem chronologyBlock_endpoint_eq_actual
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    {a b : ℝ≥0} (hab : a ≤ b) (block : OriginalChronologyBlock N)
    (duration : block.duration = b - a) (member : γ a ∈ block.domain ε) :
    block.endpoint ε (γ a) = γ b := by
  have existsPath : OriginalDynamicsExistsAt ε (γ a) :=
    ⟨alexanderRawTrajectoryTimeShift γ a, original.timeShift a⟩
  have same := congrFun ((original.timeShift a).eq_alexanderOriginalTrajectory hε) (b - a)
  change γ (a + (b - a)) = alexanderOriginalFlow ε (b - a) (γ a) at same
  rw [add_tsub_cancel_of_le hab] at same
  rw [block.endpoint_eq_originalFlow hε member existsPath, duration]
  exact same.symm

private theorem chronologyWord_of_finite_event_cover
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (events : Finset ℝ≥0) (a b : ℝ≥0) (hab : a ≤ b)
    (leftFree : ¬ OriginalCollisionAt ε γ a)
    (rightFree : ¬ OriginalCollisionAt ε γ b)
    (unique : ∀ t ∈ Icc a b, ∀ i j k l : Fin N, ∀ ω η : Boltzmann.Velocity d,
      OriginalCollisionAtPair ε γ t i j ω → OriginalCollisionAtPair ε γ t k l η →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    (cover : ∀ t ∈ Icc a b, OriginalCollisionAt ε γ t → t ∈ events) :
    ∃ word : List (OriginalChronologyBlock N),
      originalChronologyWordDuration word = b - a ∧
      γ a ∈ originalChronologyWordDomain ε word ∧
      originalChronologyWordEndpoint ε word (γ a) = γ b := by
  classical
  revert a b
  refine Finset.strongInductionOn events ?_
  intro events ih a b hab leftFree rightFree unique cover
  by_cases hasEvent : ∃ t ∈ Icc a b, OriginalCollisionAt ε γ t
  · let actual := events.filter (fun t => t ∈ Icc a b ∧ OriginalCollisionAt ε γ t)
    have nonempty : actual.Nonempty := by
      obtain ⟨t, ht, collision⟩ := hasEvent
      exact ⟨t, Finset.mem_filter.mpr ⟨cover t ht collision, ht, collision⟩⟩
    let c := actual.min' nonempty
    have hc : c ∈ actual := Finset.min'_mem actual nonempty
    have hcData := Finset.mem_filter.mp hc
    have hcBounds : c ∈ Icc a b := hcData.2.1
    have collision : OriginalCollisionAt ε γ c := hcData.2.2
    have hac : a < c := lt_of_le_of_ne hcBounds.1 (fun equal =>
      leftFree (equal.symm ▸ collision))
    have hcb : c < b := lt_of_le_of_ne hcBounds.2 (fun equal =>
      rightFree (equal ▸ collision))
    have leftGap : OriginalCollisionFreeInterval ε γ a c := by
      refine ⟨hac, Set.disjoint_left.mpr ?_⟩
      intro t ht event
      have bounds : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans hcBounds.2⟩
      have member : t ∈ actual :=
        Finset.mem_filter.mpr ⟨cover t bounds event, bounds, event⟩
      exact (not_le_of_gt ht.2) (Finset.min'_le actual t member)
    obtain ⟨r, hcr, rightGapGeometric⟩ := original.exists_contactFree_right_interval hε c
    obtain ⟨cut, hcCut, hcut⟩ := exists_between (lt_min hcb hcr)
    have hcutb : cut < b := hcut.trans_le (min_le_left b r)
    have hcutr : cut < r := hcut.trans_le (min_le_right b r)
    have haCut : a < cut := hac.trans hcCut
    have cutFree : ¬ OriginalCollisionAt ε γ cut := by
      rintro ⟨i, j, ω, event⟩
      exact rightGapGeometric cut ⟨hcCut, hcutr.le⟩ i j
        (contactAtNormal_dist hε.le event.contact)
    have rightGap : OriginalCollisionFreeInterval ε γ c cut := by
      refine ⟨hcCut, Set.disjoint_left.mpr ?_⟩
      intro t ht event
      obtain ⟨i, j, ω, event⟩ := event
      exact rightGapGeometric t ⟨ht.1, ht.2.le.trans hcutr.le⟩ i j
        (contactAtNormal_dist hε.le event.contact)
    obtain ⟨i, j, ω, selected⟩ := collision
    have cell := original.mem_oneCollisionChronologyDomain_of_isolated_collision hε
      leftGap rightGap selected leftFree cutFree
      (fun k l η other => unique c hcBounds k l i j η ω other selected)
    let block : OriginalChronologyBlock N := .oneCollision (cut - a) i j
    have headMember : γ a ∈ block.domain ε := by
      change γ a ∈ oneCollisionChronologyDomain ε ((cut - a : ℝ≥0) : ℝ) i j
      rw [NNReal.coe_sub haCut.le]
      exact cell
    have headEndpoint : block.endpoint ε (γ a) = γ cut :=
      chronologyBlock_endpoint_eq_actual original hε haCut.le block rfl headMember
    have coverTail : ∀ t ∈ Icc cut b, OriginalCollisionAt ε γ t → t ∈ events.erase c := by
      intro t ht event
      exact Finset.mem_erase.mpr ⟨ne_of_gt (hcCut.trans_le ht.1),
        cover t ⟨haCut.le.trans ht.1, ht.2⟩ event⟩
    have uniqueTail : ∀ t ∈ Icc cut b, ∀ i j k l : Fin N,
        ∀ ω η : Boltzmann.Velocity d,
        OriginalCollisionAtPair ε γ t i j ω → OriginalCollisionAtPair ε γ t k l η →
          (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
      intro t ht i j k l ω η first second
      exact unique t ⟨haCut.le.trans ht.1, ht.2⟩ i j k l ω η first second
    obtain ⟨tail, tailDuration, tailMember, tailEndpoint⟩ :=
      ih (events.erase c) (Finset.erase_ssubset hcData.1) cut b hcutb.le
        cutFree rightFree uniqueTail coverTail
    refine ⟨block :: tail, ?_, ?_, ?_⟩
    · change (cut - a) + originalChronologyWordDuration tail = b - a
      rw [tailDuration, add_comm, tsub_add_tsub_cancel hcutb.le haCut.le]
    · change γ a ∈ block.domain ε ∩ block.endpoint ε ⁻¹' originalChronologyWordDomain ε tail
      refine ⟨headMember, ?_⟩
      change block.endpoint ε (γ a) ∈ originalChronologyWordDomain ε tail
      simpa only [headEndpoint] using tailMember
    · change originalChronologyWordEndpoint ε tail (block.endpoint ε (γ a)) = γ b
      rw [headEndpoint]
      exact tailEndpoint
  · have noEvent : ∀ t ∈ Icc a b, ¬ OriginalCollisionAt ε γ t := by
      intro t ht event
      exact hasEvent ⟨t, ht, event⟩
    have cell := original.mem_zeroChronology_of_noCollision_on_Icc hε hab noEvent
    let block : OriginalChronologyBlock N := .freeFlight (b - a)
    have headEndpoint : block.endpoint ε (γ a) = γ b :=
      chronologyBlock_endpoint_eq_actual original hε hab block rfl cell
    refine ⟨[block], ?_, ?_, ?_⟩
    · simp only [originalChronologyWordDuration, block,
        OriginalChronologyBlock.duration, add_zero]
    · exact ⟨cell, Set.mem_univ _⟩
    · exact headEndpoint

/-- A compact actual original trajectory interval with free observation
endpoints and one genuine unordered pair at each event is recognized by a
finite chronological word of the literal geometric zero/one charts. The
word has exactly the elapsed duration and its actual composed endpoint is
the original incoming phase at the terminal time.

The finiteness and isolation of actual events are theorems of the source
laws. Finite-set induction only removes an already recognized actual
event; no phase equality is obtained from cardinalities, and no geometric
word-membership or replacement trajectory certificate is assumed. -/
theorem OriginalHardSphereTrajectory.exists_chronologyWord_on_Icc
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (a b : ℝ≥0) (hab : a ≤ b)
    (leftFree : ¬ OriginalCollisionAt ε γ a)
    (rightFree : ¬ OriginalCollisionAt ε γ b)
    (unique : ∀ t ∈ Icc a b, ∀ i j k l : Fin N, ∀ ω η : Boltzmann.Velocity d,
      OriginalCollisionAtPair ε γ t i j ω → OriginalCollisionAtPair ε γ t k l η →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k)) :
    ∃ word : List (OriginalChronologyBlock N),
      originalChronologyWordDuration word = b - a ∧
      γ a ∈ originalChronologyWordDomain ε word ∧
      originalChronologyWordEndpoint ε word (γ a) = γ b := by
  classical
  have finite : (originalCollisionTimes ε γ ∩ Icc a b).Finite :=
    (original.finite_originalCollisionTimes_inter_Iic hε b).subset
      (fun _ member => ⟨member.1, member.2.2⟩)
  apply chronologyWord_of_finite_event_cover original hε finite.toFinset
    a b hab leftFree rightFree unique
  intro t ht event
  simpa only [Set.Finite.mem_toFinset, Set.mem_inter_iff] using
    (show t ∈ originalCollisionTimes ε γ ∩ Icc a b from ⟨event, ht⟩)

/-- The finite-window recognition theorem specializes to a genuinely
nonsimultaneous original path without introducing a new regularity
certificate. The two contact-free cut endpoints remain explicit. -/
theorem OriginalHardSphereTrajectory.exists_chronologyWord_of_noSimultaneous
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε)
    (noSimultaneous : NoSimultaneousCollisions ε γ)
    (a b : ℝ≥0) (hab : a ≤ b)
    (leftFree : ¬ OriginalCollisionAt ε γ a)
    (rightFree : ¬ OriginalCollisionAt ε γ b) :
    ∃ word : List (OriginalChronologyBlock N),
      originalChronologyWordDuration word = b - a ∧
      γ a ∈ originalChronologyWordDomain ε word ∧
      originalChronologyWordEndpoint ε word (γ a) = γ b :=
  original.exists_chronologyWord_on_Icc hε a b hab leftFree rightFree
    (fun _ _ _ _ _ _ _ _ first second => noSimultaneous first second)

/-- Recognition on arbitrary compact real-time windows, hence also on
`[-T,T]` whenever those cut endpoints are contact-free. The real elapsed
duration is exactly `b-a`; the source restriction retains collisions and
their incoming convention at every translated time. -/
theorem RealTimeOriginalHardSphereTrajectory.exists_chronologyWord_on_Icc
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (hε : 0 < ε)
    (noSimultaneous : RealTimeNoSimultaneousCollisions ε Γ)
    (a b : ℝ) (hab : a ≤ b)
    (leftFree : ¬ RealTimeOriginalCollisionAt ε Γ a)
    (rightFree : ¬ RealTimeOriginalCollisionAt ε Γ b) :
    ∃ word : List (OriginalChronologyBlock N),
      (originalChronologyWordDuration word : ℝ) = b - a ∧
      Γ a ∈ originalChronologyWordDomain ε word ∧
      originalChronologyWordEndpoint ε word (Γ a) = Γ b := by
  let T : ℝ≥0 := (b - a).toNNReal
  have endClock : a + (T : ℝ) = b := by
    dsimp only [T]
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
    ring
  have initialFree : ¬ OriginalCollisionAt ε (realTimeTrajectoryRestrictFrom Γ a) 0 := by
    rintro ⟨i, j, ω, event⟩
    have actual := (original.collisionAtPair_restrictFrom_iff a 0).1 event
    exact leftFree ⟨i, j, ω, by simpa only [NNReal.coe_zero, add_zero] using actual⟩
  have terminalFree : ¬ OriginalCollisionAt ε (realTimeTrajectoryRestrictFrom Γ a) T := by
    rintro ⟨i, j, ω, event⟩
    have actual := (original.collisionAtPair_restrictFrom_iff a T).1 event
    exact rightFree ⟨i, j, ω, by simpa only [endClock] using actual⟩
  obtain ⟨word, duration, member, endpoint⟩ :=
    (original.restrictFrom a).exists_chronologyWord_of_noSimultaneous hε
      (original.noSimultaneousCollisions_restrictFrom noSimultaneous a)
      0 T zero_le initialFree terminalFree
  refine ⟨word, ?_, ?_, ?_⟩
  · rw [duration, tsub_zero]
    exact Real.coe_toNNReal _ (sub_nonneg.mpr hab)
  · simpa only [realTimeTrajectoryRestrictFrom, NNReal.coe_zero, add_zero] using member
  · simpa only [realTimeTrajectoryRestrictFrom, NNReal.coe_zero, add_zero, endClock] using endpoint

end Boltzmann.HardSphere
