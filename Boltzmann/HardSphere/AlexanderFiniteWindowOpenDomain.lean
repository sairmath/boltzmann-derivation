module

public import Boltzmann.HardSphere.AlexanderOriginalFiniteWordRealization
public import Boltzmann.HardSphere.AlexanderFiniteChronologyRecognition
public import Boltzmann.HardSphere.AlexanderOriginalFlowNullity
public import Boltzmann.HardSphere.AlexanderNonoverlapSupport

/-!
# A genuine open finite-window domain from nonempty physical words

The displayed domain is the literal union of the existing recursive
zero/one collision-word domains with exactly the prescribed total duration.
Only nonempty words occur: in particular the unrestricted empty-word
domain is never declared physically admissible when the horizon is zero.

Word membership constructs actual local original laws on an open real
interval containing the whole closed horizon, using the proved primitive
realizations and genuine concatenation theorem. No original trajectory,
realization certificate, or future regularity premise is supplied for
that membership-to-existence implication.

Every existing fixed-time regular state belongs to the union. This uses
the actual regular original path, its proved no-simultaneity, contact-free
cut endpoints, and the exact finite-word recognition theorem. A zero-time
free block makes the recognized word nonempty without changing its
duration or endpoint. Thus the union is conull and relatively dense in
the literal nonoverlap carrier for the source dimension and diameter.

This domain still excludes every initial active contact. Its one-collision
blocks do not cover distinct simultaneous matching edges. Therefore this
is NOT the full ordinary collision-quotient finite-window theorem, an
all-real invariant/residual domain, or a replacement for the missing
collision-boundary and matching-event charts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter MeasureTheory Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- The genuine union over all nonempty physical words of exactly the
fixed nonnegative duration. Both the recursive carrier and elapsed time
are the existing literal word definitions. -/
def alexanderFiniteWindowOpenDomain (d N : ℕ) (ε : ℝ) (T : ℝ≥0) :
    Set (Boltzmann.Configuration d N) :=
  ⋃ (word : List (OriginalChronologyBlock N)) (_nonempty : word ≠ [])
    (_duration : originalChronologyWordDuration word = T),
      originalChronologyWordDomain ε word

/-- Membership retains a nonempty concrete word, its exact total duration,
and membership in its genuine state-dependent recursive carrier. -/
theorem mem_alexanderFiniteWindowOpenDomain_iff
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {Z : Boltzmann.Configuration d N} :
    Z ∈ alexanderFiniteWindowOpenDomain d N ε T ↔
      ∃ word : List (OriginalChronologyBlock N), word ≠ [] ∧
        originalChronologyWordDuration word = T ∧
        Z ∈ originalChronologyWordDomain ε word := by
  simp only [alexanderFiniteWindowOpenDomain, Set.mem_iUnion, exists_prop]

/-- Arbitrary unions of the genuine open word domains are open. No
measurability or global-existence assumption is used for this topology. -/
theorem isOpen_alexanderFiniteWindowOpenDomain
    (d N : ℕ) (ε : ℝ) (T : ℝ≥0) :
    IsOpen (alexanderFiniteWindowOpenDomain d N ε T) := by
  apply isOpen_iUnion
  intro word
  apply isOpen_iUnion
  intro _nonempty
  apply isOpen_iUnion
  intro _duration
  exact isOpen_originalChronologyWordDomain ε word

/-- Every configuration in this particular window domain is strictly
separated at its initial time, including when the duration is zero. -/
theorem alexanderFiniteWindowOpenDomain_strictlySeparated_initial
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {Z : Boltzmann.Configuration d N}
    (member : Z ∈ alexanderFiniteWindowOpenDomain d N ε T)
    (i j : Fin N) (distinct : i ≠ j) : ε < dist (Z i).1 (Z j).1 := by
  obtain ⟨word, nonempty, _duration, wordMember⟩ :=
    mem_alexanderFiniteWindowOpenDomain_iff.mp member
  exact originalChronologyWordDomain_strictlySeparated_initial
    nonempty wordMember i j distinct

/-- The open word union is contained in the exact nonoverlap carrier;
no overlapping states enter through an unrestricted empty word. -/
theorem alexanderFiniteWindowOpenDomain_subset_nonoverlap
    (d N : ℕ) (ε : ℝ) (T : ℝ≥0) :
    alexanderFiniteWindowOpenDomain d N ε T ⊆ Boltzmann.nonoverlapSet d N ε := by
  intro Z member i j distinct
  exact (alexanderFiniteWindowOpenDomain_strictlySeparated_initial member i j distinct).le

/-- Initial active contacts are genuinely outside this chart union.
This records why its openness is not yet ordinary-quotient coverage. -/
theorem not_mem_alexanderFiniteWindowOpenDomain_of_activeContact
    {d N : ℕ} {ε : ℝ} {T : ℝ≥0} {Z : Boltzmann.Configuration d N}
    {i j : Fin N} (active : ActiveContact ε Z i j) :
    Z ∉ alexanderFiniteWindowOpenDomain d N ε T := by
  intro member
  exact (ne_of_gt (alexanderFiniteWindowOpenDomain_strictlySeparated_initial
    member i j active.1)) active.2

/-- Actual membership constructs a local finite physical path with both
free endpoint germs. The realization predicate is the conclusion, not a
replacement certificate supplied as a premise. -/
theorem exists_finiteWindowRealization_of_mem_alexanderFiniteWindowOpenDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ alexanderFiniteWindowOpenDomain d N ε T) :
    ∃ W : Boltzmann.Configuration d N, OriginalFiniteWindowRealization ε T Z W := by
  obtain ⟨word, nonempty, duration, wordMember⟩ :=
    mem_alexanderFiniteWindowOpenDomain_iff.mp member
  refine ⟨originalChronologyWordEndpoint ε word Z, ?_⟩
  simpa only [duration] using
    originalChronologyWord_finiteWindowRealization hε word nonempty wordMember

/-- Expanded source-facing local existence: the real path is genuinely
original on an open interval containing every time in the closed horizon,
and starts at the supplied phase. This includes `T = 0`. -/
theorem exists_localOriginal_of_mem_alexanderFiniteWindowOpenDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ alexanderFiniteWindowOpenDomain d N ε T) :
    ∃ (Γ : ℝ → Boltzmann.Configuration d N) (a b : ℝ),
      a < 0 ∧ (T : ℝ) < b ∧ Icc (0 : ℝ) (T : ℝ) ⊆ Ioo a b ∧
        OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧ Γ 0 = Z := by
  obtain ⟨_W, Γ, a, b, ha, hTb, original, initial, _terminal,
    _initialGerm, _terminalGerm⟩ :=
      exists_finiteWindowRealization_of_mem_alexanderFiniteWindowOpenDomain hε member
  refine ⟨Γ, a, b, ha, hTb, ?_, original, initial⟩
  intro t ht
  exact ⟨ha.trans_le ht.1, ht.2.trans_lt hTb⟩

/-- The existing exact fixed-time regular carrier lies in the genuinely
open word union. All trajectory and no-simultaneity inputs are derived
from the actual exceptional-set exclusion. A zero-duration free block
preserves the exact horizon and handles empty recognition words safely. -/
theorem alexanderOriginalFixedTimeRegularSet_subset_finiteWindowOpenDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalFixedTimeRegularSet d N ε T ⊆
      alexanderFiniteWindowOpenDomain d N ε T := by
  intro Z member
  obtain ⟨initial, regular, terminalFree⟩ :=
    mem_alexanderOriginalFixedTimeRegularSet_iff.mp member
  obtain ⟨constructed, _, _, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε (extendedGoverningProperty d N ε) Z regular
  let c : ExtendedDynamicsCertificate ε Z := constructed
  have original := c.originalHardSphereTrajectory_of_notMem_exceptional regular initial
  have firstFree : ¬ OriginalCollisionAt ε c.trajectory 0 := by
    rintro ⟨i, j, ω, event⟩
    have distance := contactAtNormal_dist hε.le event.contact
    rw [c.initial] at distance
    exact notMem_linearExceptionalSet_of_dynamical regular
      (Or.inl (Or.inl ⟨i, j, distance⟩))
  have sameTerminal : c.trajectory T = alexanderOriginalFlow ε T Z :=
    congrFun (original.eq_alexanderOriginalTrajectory hε) T
  have lastFree : ¬ OriginalCollisionAt ε c.trajectory T := by
    rintro ⟨i, j, ω, event⟩
    apply terminalFree
    have distance := contactAtNormal_dist hε.le event.contact
    rw [sameTerminal] at distance
    exact ⟨i, j, distance⟩
  obtain ⟨word, duration, wordMember, _endpoint⟩ :=
    original.exists_chronologyWord_of_noSimultaneous hε
      (c.noSimultaneousCollisions_of_notMem_exceptional regular)
      0 T zero_le firstFree lastFree
  have wordAtInitial : Z ∈ originalChronologyWordDomain ε word := by
    simpa only [c.initial] using wordMember
  have zeroCell : Z ∈ originalZeroCollisionChronologyDomain d N ε 0 := by
    apply mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
    intro i j distinct
    have unequal : dist (Z i).1 (Z j).1 ≠ ε := by
      intro distance
      exact notMem_linearExceptionalSet_of_dynamical regular
        (Or.inl (Or.inl ⟨i, j, distance⟩))
    exact lt_of_le_of_ne (initial i j distinct) unequal.symm
  have zeroEndpoint :
      (OriginalChronologyBlock.freeFlight (0 : ℝ≥0)).endpoint ε Z = Z := by
    funext i
    simp only [OriginalChronologyBlock.endpoint, NNReal.coe_zero,
      configurationFreeTransport, freeTransport_zero]
  apply mem_alexanderFiniteWindowOpenDomain_iff.mpr
  refine ⟨OriginalChronologyBlock.freeFlight 0 :: word, List.cons_ne_nil _ _, ?_, ?_⟩
  · simpa only [originalChronologyWordDuration, OriginalChronologyBlock.duration,
      zero_add, tsub_zero] using duration
  · change Z ∈ (OriginalChronologyBlock.freeFlight (0 : ℝ≥0)).domain ε ∩
      (OriginalChronologyBlock.freeFlight (0 : ℝ≥0)).endpoint ε ⁻¹'
        originalChronologyWordDomain ε word
    refine ⟨zeroCell, ?_⟩
    change (OriginalChronologyBlock.freeFlight (0 : ℝ≥0)).endpoint ε Z ∈
      originalChronologyWordDomain ε word
    rw [zeroEndpoint]
    exact wordAtInitial

/-- For each fixed horizon, almost every literal nonoverlap state belongs
to the constructed open domain. The horizon is fixed before the AE
quantifier; there is no uncountable union of exceptional time sets. -/
theorem ae_mem_alexanderFiniteWindowOpenDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∈ alexanderFiniteWindowOpenDomain d N ε T :=
  (ae_mem_alexanderOriginalFixedTimeRegularSet hd hε T).mono
    (fun _ member =>
      alexanderOriginalFixedTimeRegularSet_subset_finiteWindowOpenDomain hd hε T member)

/-- The true nonoverlap support theorem upgrades this fixed-horizon
conullness to density relative to the entire nonoverlap carrier, including
its contact boundary. It does not place boundary states in the open union. -/
theorem nonoverlap_subset_closure_alexanderFiniteWindowOpenDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    Boltzmann.nonoverlapSet d N ε ⊆ closure (alexanderFiniteWindowOpenDomain d N ε T) :=
  nonoverlap_subset_closure_of_ae hε (ae_mem_alexanderFiniteWindowOpenDomain hd hε T)

end Boltzmann.HardSphere
