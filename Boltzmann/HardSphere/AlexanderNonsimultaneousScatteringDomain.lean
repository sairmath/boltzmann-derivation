module

public import Boltzmann.HardSphere.AlexanderNonsimultaneousScatteringWord
public import Boltzmann.HardSphere.AlexanderScatteringQuotientFlow
public import Boltzmann.HardSphere.AlexanderFiniteChronologyRecognition

/-!
# An open invariant quotient carrier with genuine nonsimultaneous originals

The carrier is the union of actual real-time translates of the constructed
positive-duration scattering word cells. Each translated point has a genuine
whole-real nonsimultaneous original through its incoming representative.
Conversely, actual chronology recognition puts every nonsimultaneous original
with two geometric integer tails in this SAME carrier, even when the observed
phase itself is an incoming collision.

Openness uses the real action's proved continuity on the original scattering
domain and the exact inverse law. No raw incoming section is asserted
continuous. Raw-phase closedness and the final consumer remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic

/-- The union of genuine time-translated positive-duration geometric
word cells, in the unchanged full ordinary collision quotient. -/
def alexanderNonsimultaneousScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    Set (AlexanderCollisionQuotient d N ε positive) :=
  ⋃ (word : List (OriginalChronologyBlock N)) (_ : 0 < originalChronologyWordDuration word)
    (s : ℝ), alexanderCollisionQuotientRealTimeFlow positive s ''
      alexanderNonsimultaneousScatteringWordQuotientDomain positive word

/-- Exact geometric-word and physical-time membership data for this
carrier. Its definition does not assume a nonsimultaneity certificate. -/
theorem mem_alexanderNonsimultaneousScatteringQuotientDomain_iff
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε)
    (q : AlexanderCollisionQuotient d N ε positive) :
    q ∈ alexanderNonsimultaneousScatteringQuotientDomain positive ↔
      ∃ word : List (OriginalChronologyBlock N), 0 < originalChronologyWordDuration word ∧
        ∃ (s : ℝ) (p : AlexanderCollisionQuotient d N ε positive),
          p ∈ alexanderNonsimultaneousScatteringWordQuotientDomain positive word ∧
          alexanderCollisionQuotientRealTimeFlow positive s p = q := by
  simp only [alexanderNonsimultaneousScatteringQuotientDomain, mem_iUnion, exists_prop, mem_image]

/-- Actual real-time images of open subsets of the original scattering
domain are open in the full quotient. The inverse identity and continuity
on the SAME proved invariant domain justify this image statement. -/
theorem isOpen_image_quotientFlow_of_subset_scatteringDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε)
    {U : Set (AlexanderCollisionQuotient d N ε positive)}
    (contained : U ⊆ alexanderScatteringQuotientDomain dimension positive)
    (openU : IsOpen U) (t : ℝ) :
    IsOpen (alexanderCollisionQuotientRealTimeFlow positive t '' U) := by
  have description : alexanderCollisionQuotientRealTimeFlow positive t '' U =
      alexanderScatteringQuotientDomain dimension positive ∩
        alexanderCollisionQuotientRealTimeFlow positive (-t) ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨p, member, rfl⟩
      refine ⟨alexanderScatteringQuotientDomain_mapsTo dimension positive t (contained member), ?_⟩
      simpa only [mem_preimage, alexanderCollisionQuotientRealTimeFlow_neg_apply] using member
    · rintro ⟨_member, earlier⟩
      refine ⟨alexanderCollisionQuotientRealTimeFlow positive (-t) q, earlier, ?_⟩
      simpa only [neg_neg] using alexanderCollisionQuotientRealTimeFlow_neg_apply positive (-t) q
  rw [description]
  exact ((continuousOn_alexanderCollisionQuotientRealTimeFlow positive (-t)).mono
    (alexanderScatteringQuotientDomain_subset_invariantCarrier dimension positive)).isOpen_inter_preimage
      (isOpen_alexanderScatteringQuotientDomain dimension positive) openU

/-- Every geometric word cell and its actual real-time translates
are open in the full quotient, hence so is their complete union. -/
theorem isOpen_alexanderNonsimultaneousScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsOpen (alexanderNonsimultaneousScatteringQuotientDomain (d := d) (N := N) positive) := by
  apply isOpen_iUnion
  intro word
  apply isOpen_iUnion
  intro duration
  apply isOpen_iUnion
  intro s
  exact isOpen_image_quotientFlow_of_subset_scatteringDomain dimension positive
    (scatteringWordQuotientDomain_subset_scatteringDomain dimension positive word duration)
    (isOpen_alexanderNonsimultaneousScatteringWordQuotientDomain positive word) s

/-- This nonsimultaneous carrier lies in the SAME original invariant
scattering domain; no change of physical quotient is made. -/
theorem nonsimultaneousScatteringQuotientDomain_subset_scatteringDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    alexanderNonsimultaneousScatteringQuotientDomain (d := d) (N := N) positive ⊆
      alexanderScatteringQuotientDomain dimension positive := by
  intro q member
  obtain ⟨word, duration, s, p, cell, rfl⟩ :=
    (mem_alexanderNonsimultaneousScatteringQuotientDomain_iff positive q).mp member
  exact alexanderScatteringQuotientDomain_mapsTo dimension positive s
    (scatteringWordQuotientDomain_subset_scatteringDomain dimension positive word duration cell)

/-- Every point of this SAME open carrier has a constructed whole-real
original with genuine global unordered nonsimultaneity and the displayed
incoming initial representative. These physical laws are conclusions. -/
theorem exists_nonsimultaneousOriginal_of_mem_nonsimultaneousScatteringDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε)
    {q : AlexanderCollisionQuotient d N ε positive}
    (member : q ∈ alexanderNonsimultaneousScatteringQuotientDomain positive) :
    ∃ Γ : ℝ → Boltzmann.Configuration d N,
      RealTimeOriginalHardSphereTrajectory ε Γ ∧ RealTimeNoSimultaneousCollisions ε Γ ∧
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        Γ 0 = z.1.1 ∧ alexanderCollisionQuotientMk positive z = q := by
  obtain ⟨word, duration, s, p, cell, imageEq⟩ :=
    (mem_alexanderNonsimultaneousScatteringQuotientDomain_iff positive q).mp member
  obtain ⟨Γ, original, unique, z, initial, represents, _future, _past⟩ :=
    exists_nonsimultaneousOriginal_of_mem_scatteringWordQuotientDomain positive word duration cell
  refine ⟨fun t => Γ (s + t), original.translateTime s, unique.translateTime s,
    original.alexanderOrdinaryConfigurationAt positive s, ?_, ?_⟩
  · change Γ (s + 0) = Γ s
    rw [add_zero]
  · have observed := original.quotientFlow_eq positive z initial s
    rw [represents] at observed
    exact observed.symm.trans imageEq

/-- The actual real-time group preserves this SAME nonsimultaneous
carrier. The proof shifts genuine cell origins rather than assuming
nonsimultaneity of an arbitrary representative outside the carrier. -/
theorem alexanderNonsimultaneousScatteringQuotientDomain_mapsTo
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (t : ℝ) :
    MapsTo (alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) positive t)
      (alexanderNonsimultaneousScatteringQuotientDomain positive)
      (alexanderNonsimultaneousScatteringQuotientDomain positive) := by
  intro q member
  obtain ⟨word, duration, s, p, cell, rfl⟩ :=
    (mem_alexanderNonsimultaneousScatteringQuotientDomain_iff positive q).mp member
  apply (mem_alexanderNonsimultaneousScatteringQuotientDomain_iff positive _).mpr
  exact ⟨word, duration, s + t, p, cell, alexanderCollisionQuotientRealTimeFlow_add positive s t p⟩

/-- The inverse gives the exact invariant preimage identity on the
full quotient, retaining the same nonsimultaneous carrier on both sides. -/
theorem preimage_nonsimultaneousScatteringQuotientDomain_flow
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (t : ℝ) :
    alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) positive t ⁻¹'
        alexanderNonsimultaneousScatteringQuotientDomain positive =
      alexanderNonsimultaneousScatteringQuotientDomain positive := by
  ext q
  constructor
  · intro member
    have back := alexanderNonsimultaneousScatteringQuotientDomain_mapsTo positive (-t) member
    simpa only [alexanderCollisionQuotientRealTimeFlow_neg_apply] using back
  · exact fun member => alexanderNonsimultaneousScatteringQuotientDomain_mapsTo positive t member

/-- Actual chronology recognition covers ANY nonsimultaneous original
with the two displayed integer tails. Its observed initial phase may be
an incoming collision; only the two distant cuts are required free. -/
theorem mem_nonsimultaneousScatteringDomain_of_realTimeOriginal
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (positive : 0 < ε) (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (unique : RealTimeNoSimultaneousCollisions ε Γ)
    (z : AlexanderOrdinaryConfiguration d N ε) (initial : Γ 0 = z.1.1)
    (n : ℕ) (nonzero : 0 < n)
    (future : Γ (n : ℝ) ∈ alexanderNondegenerateFreeTailDomain d N ε)
    (past : reverseConfigurationVelocities (Γ (-(n : ℝ))) ∈
      alexanderNondegenerateFreeTailDomain d N ε) :
    alexanderCollisionQuotientMk positive z ∈ alexanderNonsimultaneousScatteringQuotientDomain positive := by
  have positiveN : (0 : ℝ) < n := by exact_mod_cast nonzero
  have leftFree : ¬ RealTimeOriginalCollisionAt ε Γ (-(n : ℝ)) := by
    rintro ⟨i, j, ω, collision⟩
    have strict : ε < dist (Γ (-(n : ℝ)) i).1 (Γ (-(n : ℝ)) j).1 := by
      simpa only [configurationFreeTransport, freeTransport_zero] using
        alexander_strictFree_of_reversedTail past (show (0 : ℝ) ≤ 0 from le_rfl) i j collision.distinct
    exact (ne_of_gt strict) (contactAtNormal_dist positive.le collision.contact)
  have rightFree : ¬ RealTimeOriginalCollisionAt ε Γ (n : ℝ) := by
    rintro ⟨i, j, ω, collision⟩
    have strict : ε < dist (Γ (n : ℝ) i).1 (Γ (n : ℝ) j).1 := by
      simpa only [configurationFreeTransport, freeTransport_zero] using
        (future i j collision.distinct).2 0 le_rfl
    exact (ne_of_gt strict) (contactAtNormal_dist positive.le collision.contact)
  obtain ⟨word, duration, wordMember, endpoint⟩ := original.exists_chronologyWord_on_Icc
    positive unique (-(n : ℝ)) (n : ℝ) (by linarith) leftFree rightFree
  have durationPositive : 0 < originalChronologyWordDuration word := by
    change (0 : ℝ) < (originalChronologyWordDuration word : ℝ)
    rw [duration]
    linarith
  let earlier := original.alexanderOrdinaryConfigurationAt positive (-(n : ℝ))
  have geometric : earlier.1.1 ∈ alexanderNonsimultaneousScatteringWordDomain ε word := by
    refine ⟨past, wordMember, ?_⟩
    change originalChronologyWordEndpoint ε word (Γ (-(n : ℝ))) ∈
      alexanderNondegenerateFreeTailDomain d N ε
    rw [endpoint]
    exact future
  apply (mem_alexanderNonsimultaneousScatteringQuotientDomain_iff positive _).mpr
  refine ⟨word, durationPositive, (n : ℝ), alexanderCollisionQuotientMk positive earlier,
    ⟨earlier, geometric, rfl⟩, ?_⟩
  have observed := (original.translateTime (-(n : ℝ))).quotientFlow_eq positive earlier
    (by change Γ (-(n : ℝ) + 0) = Γ (-(n : ℝ)); rw [add_zero]) (n : ℝ)
  refine observed.trans ?_
  apply congrArg (alexanderCollisionQuotientMk positive)
  apply Subtype.ext
  apply Subtype.ext
  change Γ (-(n : ℝ) + (n : ℝ)) = z.1.1
  rw [neg_add_cancel]
  exact initial

/-- Actual original laws select strict-incoming representatives. Thus
equality of their initial classes gives equality of literal phases, then
whole-real path equality. Arbitrary quotient representatives are not
mistaken for equal raw phases. -/
theorem RealTimeOriginalHardSphereTrajectory.trajectory_eq_of_initial_class_eq
    {d N : ℕ} {ε : ℝ} {Γ Δ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ)
    (other : RealTimeOriginalHardSphereTrajectory ε Δ) (positive : 0 < ε)
    (z w : AlexanderOrdinaryConfiguration d N ε)
    (initial : Γ 0 = z.1.1) (otherInitial : Δ 0 = w.1.1)
    (sameClass : alexanderCollisionQuotientMk positive z = alexanderCollisionQuotientMk positive w) :
    Γ = Δ := by
  have incoming : AllActiveContactsStrictIncoming ε z.1.1 := by
    rw [← initial]
    exact (original.on_openInterval (a := -1) (b := 1) (by norm_num)).allActiveContactsStrictIncoming
      positive (by constructor <;> norm_num)
  have otherIncoming : AllActiveContactsStrictIncoming ε w.1.1 := by
    rw [← otherInitial]
    exact (other.on_openInterval (a := -1) (b := 1) (by norm_num)).allActiveContactsStrictIncoming
      positive (by constructor <;> norm_num)
  have samePhase := congrArg (fun v : AlexanderOrdinaryConfiguration d N ε => v.1.1)
    (alexanderCollisionQuotientMk_injOn_strictIncoming positive incoming otherIncoming sameClass)
  exact original.trajectory_eq_of_eq_at other positive 0 (initial.trans (samePhase.trans otherInitial.symm))

/-- EVERY genuine original through a member of the constructed carrier
is globally nonsimultaneous, not only its chosen geometric-word witness.
The comparison uses strict-incoming phase uniqueness in the actual quotient. -/
theorem RealTimeOriginalHardSphereTrajectory.noSimultaneous_of_mem_nonsimultaneousScatteringDomain
    {d N : ℕ} {ε : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : RealTimeOriginalHardSphereTrajectory ε Γ) (positive : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) (initial : Γ 0 = z.1.1)
    (member : alexanderCollisionQuotientMk positive z ∈
      alexanderNonsimultaneousScatteringQuotientDomain positive) :
    RealTimeNoSimultaneousCollisions ε Γ := by
  obtain ⟨Δ, other, unique, w, otherInitial, represents⟩ :=
    exists_nonsimultaneousOriginal_of_mem_nonsimultaneousScatteringDomain positive member
  have same := original.trajectory_eq_of_initial_class_eq other positive z w initial otherInitial
    represents.symm
  simpa only [same] using unique

end Boltzmann.HardSphere
