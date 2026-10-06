module

public import Boltzmann.HardSphere.AlexanderRelativeFreeFlight
public import Boltzmann.HardSphere.AlexanderTruncatedHistoryWindow
public import Boltzmann.HardSphere.AlexanderTruncatedChronologyDomain

/-!
# Recognizing actual history-dependent truncated chronology windows

The concrete Boolean history rule is identified with the enabled-contact
locus on the actual incoming word. Moving a window does not restart the
rule: all collisions before its absolute left clock stay in that word.
The two flights of an isolated event use the old and updated words.
Geometric unordered-pair uniqueness is needed only to exclude other pairs
at the two values of the event endpoint. No global integral claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- On a genuine incoming word, the certificate's collision iff is exactly
the fixed graph's non-strict enabled-contact locus. Normals and both pair
orientations are preserved, not replaced with an assumed event test. -/
theorem ModifiedDynamicsCertificate.truncatedCollisionAt_iff_mem_enabledContactLocus
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    {T : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory T word) :
    Boltzmann.HardSphere.CollisionAt ε certificate.trajectory T ↔
      certificate.trajectory T ∈ alexanderTruncatedEnabledContactLocus ε Λ Γ word := by
  simp only [alexanderTruncatedEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, ω, collision⟩
    have contact := collision.precollisional.2.1
    have gate := ((certificate.exists_collisionAtPair_iff T collision.precollisional.1).mp
      ⟨ω, collision⟩).2
    refine ⟨i, j, ⟨collision.precollisional.1,
      contactAtNormal_dist certificate.diameter_positive.le contact⟩, ?_, ?_⟩
    · rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient _ i j ω contact]
      exact mul_nonpos_of_nonneg_of_nonpos certificate.diameter_positive.le collision.precollisional.2.2
    · exact (alexanderTruncatedHistoryGoverningProperty_eq_true_iff certificate.admissible
        actual i j collision.precollisional.1).mp gate
  · rintro ⟨i, j, contact, scalar, gate⟩
    obtain ⟨ω, normal⟩ :=
      (exists_contactAtNormal_iff_dist_eq certificate.diameter_positive _ _).mpr contact.2
    have incoming : collisionCoefficient (certificate.trajectory T i).2
        (certificate.trajectory T j).2 ω ≤ 0 := by
      rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient _ i j ω normal] at scalar
      exact nonpos_of_mul_nonpos_right scalar certificate.diameter_positive
    have enabled := (alexanderTruncatedHistoryGoverningProperty_eq_true_iff
      certificate.admissible actual i j contact.1).mpr gate
    obtain ⟨ν, collision⟩ := (certificate.exists_collisionAtPair_iff T contact.1).mpr
      ⟨⟨ω, contact.1, normal, incoming⟩, enabled⟩
    exact ⟨i, j, ν, collision⟩

/-- A closed event-free physical window satisfies the open compact flight
test with its complete earlier word. Its left clock need not be zero. -/
theorem ModifiedDynamicsCertificate.truncated_mem_freeFlightDomain_of_noCollision
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    {a b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word) (order : a ≤ b)
    (none : ∀ t, a ≤ t → t ≤ b → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t) :
    certificate.trajectory a ∈ alexanderTruncatedFreeFlightDomain ε Λ Γ word (b - a) := by
  intro s bounds enabled
  let t : ℝ≥0 := ⟨(a : ℝ) + s, add_nonneg a.property bounds.1⟩
  have lower : a ≤ t := by change (a : ℝ) ≤ (a : ℝ) + s; linarith [bounds.1]
  have upper : t ≤ b := by
    have bound := bounds.2
    rw [NNReal.coe_sub order] at bound
    change (a : ℝ) + s ≤ (b : ℝ)
    linarith
  have elapsed : (t : ℝ) - (a : ℝ) = s := by
    change (a : ℝ) + s - (a : ℝ) = s
    ring
  have phase := forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
    certificate.freeFlightTrajectory lower (fun u ha hu => none u ha (hu.le.trans upper))
  rw [elapsed] at phase
  have past := actual.extendObservation lower (fun u ha hu => none u ha (hu.le.trans upper))
  have member : certificate.trajectory t ∈ alexanderTruncatedEnabledContactLocus ε Λ Γ word := by
    rwa [phase]
  exact none t lower upper ((certificate.truncatedCollisionAt_iff_mem_enabledContactLocus past).mpr member)

private theorem truncated_other_enabled_implies_enabled
    {d N Λ Γ : ℕ} {ε : ℝ} {word : List (AlexanderBackwardPair N)}
    {p : AlexanderBackwardPair N} {Z : Boltzmann.Configuration d N}
    (member : Z ∈ alexanderTruncatedOtherEnabledContactLocus ε Λ Γ word p) :
    Z ∈ alexanderTruncatedEnabledContactLocus ε Λ Γ word := by
  simp only [alexanderTruncatedOtherEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq] at member
  obtain ⟨i, j, contact, scalar, gate, _⟩ := member
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, contact, scalar, gate⟩⟩

private theorem truncated_not_other_enabled_of_unique_positions
    {d N Λ Γ : ℕ} {ε : ℝ} {word : List (AlexanderBackwardPair N)}
    {p : AlexanderBackwardPair N} {Z W : Boltzmann.Configuration d N}
    (unique : HasUniqueContactPair ε Z) (selected : ActiveContact ε Z p.1.1 p.1.2)
    (positions : ∀ k, (W k).1 = (Z k).1) :
    W ∉ alexanderTruncatedOtherEnabledContactLocus ε Λ Γ word p := by
  intro member
  simp only [alexanderTruncatedOtherEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq] at member
  obtain ⟨i, j, contact, _, _, other⟩ := member
  have actual : dist (Z i).1 (Z j).1 = ε := by
    have equality : dist (W i).1 (W j).1 = ε := contact.2
    rwa [positions i, positions j] at equality
  exact other (unique i j p.1.1 p.1.2 contact.1 selected.1 actual selected.2)

/-- An actual isolated interior event belongs to the history-sensitive
one-collision source. The past word, absolute clocks, canonical pair and
oriented normal all come from the same physical trajectory. -/
theorem ModifiedDynamicsCertificate.truncated_mem_oneCollisionDomain_of_isolated_collision
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    {a c b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word)
    (leftGap : CollisionFreeInterval ε certificate.trajectory a c)
    (rightGap : CollisionFreeInterval ε certificate.trajectory c b)
    (leftFree : ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory a)
    (rightFree : ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory b)
    (p : AlexanderBackwardPair N) {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε certificate.trajectory c p.1.1 p.1.2 ω)
    (unique : HasUniqueContactPair ε (certificate.trajectory c)) :
    certificate.trajectory a ∈ alexanderTruncatedOneCollisionDomain ε
      ((b : ℝ) - (a : ℝ)) Λ Γ word p := by
  have beforeNone (t : ℝ≥0) (lower : a ≤ t) (upper : t < c) :
      ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t := by
    rcases eq_or_lt_of_le lower with rfl | later
    · exact leftFree
    · exact Set.disjoint_left.mp leftGap.2 ⟨later, upper⟩
  have afterNone (t : ℝ≥0) (lower : c < t) (upper : t ≤ b) :
      ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t := by
    rcases lt_or_eq_of_le upper with earlier | rfl
    · exact Set.disjoint_left.mp rightGap.2 ⟨lower, earlier⟩
    · exact rightFree
  have incoming (t : ℝ≥0) (lower : a ≤ t) (upper : t ≤ c) :
      certificate.trajectory t =
        configurationFreeTransport ((t : ℝ) - (a : ℝ)) (certificate.trajectory a) :=
    forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
      certificate.freeFlightTrajectory lower (fun u hu ht => beforeNone u hu (ht.trans_le upper))
  have past (t : ℝ≥0) (lower : a ≤ t) (upper : t ≤ c) :
      ActualBackwardCollisionWord ε certificate.trajectory t word :=
    actual.extendObservation lower (fun u hu ht => beforeNone u hu (ht.trans_le upper))
  have atEvent := incoming c leftGap.1.le le_rfl
  have contact := collision.precollisional.2.1
  have coefficient := collisionCoefficient_lt_zero_of_collisionAtPair certificate.admissible collision
  rw [atEvent] at contact coefficient
  have rootData := oneCollision_data_of_strictContact certificate.diameter_positive
    (certificate.trajectory a) p.1.1 p.1.2 ω contact coefficient
    (sub_pos.mpr (show (a : ℝ) < (c : ℝ) from leftGap.1))
    (sub_lt_sub_right (show (c : ℝ) < (b : ℝ) from rightGap.1) (a : ℝ))
  have selected : ActiveContact ε (certificate.trajectory c) p.1.1 p.1.2 :=
    ⟨ne_of_lt p.2, contactAtNormal_dist certificate.diameter_positive.le collision.precollisional.2.1⟩
  have enabled := ((certificate.exists_collisionAtPair_iff c (ne_of_lt p.2)).mp ⟨ω, collision⟩).2
  have gate := (alexanderTruncatedHistoryGoverningProperty_eq_true_iff certificate.admissible
    (past c leftGap.1.le le_rfl) p.1.1 p.1.2 (ne_of_lt p.2)).mp enabled
  refine ⟨certificate.diameter_positive,
    sub_pos.mpr (show (a : ℝ) < (b : ℝ) from leftGap.1.trans rightGap.1), rootData.2.2, gate, ?_⟩
  intro u hu
  constructor
  · let t : ℝ≥0 := ⟨(a : ℝ) + u * ((c : ℝ) - a),
      add_nonneg a.property (mul_nonneg hu.1 (sub_nonneg.mpr leftGap.1.le))⟩
    have lower : a ≤ t := by
      change (a : ℝ) ≤ (a : ℝ) + u * ((c : ℝ) - a)
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr (show (a : ℝ) ≤ (c : ℝ) from leftGap.1.le))]
    have upper : t ≤ c := by
      change (a : ℝ) + u * ((c : ℝ) - a) ≤ c
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2)
        (sub_nonneg.mpr (show (a : ℝ) ≤ (c : ℝ) from leftGap.1.le))]
    have elapsed : (t : ℝ) - a = u * ((c : ℝ) - a) := by
      change (a : ℝ) + u * ((c : ℝ) - a) - a = u * ((c : ℝ) - a)
      ring
    have state : oneCollisionIncomingFlight ε p.1.1 p.1.2 (certificate.trajectory a) u =
        certificate.trajectory t := by
      unfold oneCollisionIncomingFlight
      rw [rootData.1]
      simpa only [elapsed] using (incoming t lower upper).symm
    rw [state]
    by_cases atCollision : t = c
    · rw [atCollision]
      exact truncated_not_other_enabled_of_unique_positions unique selected (fun _ => rfl)
    · intro member
      exact beforeNone t lower (lt_of_le_of_ne upper atCollision)
        ((certificate.truncatedCollisionAt_iff_mem_enabledContactLocus (past t lower upper)).mpr
          (truncated_other_enabled_implies_enabled member))
  · let W := configurationCollisionUpdate (certificate.trajectory c) p.1.1 p.1.2 ω
    have branchState : oneCollisionOutgoingFlight ε ((b : ℝ) - a) p.1.1 p.1.2
        (certificate.trajectory a) u = configurationFreeTransport (u * ((b : ℝ) - c)) W := by
      unfold oneCollisionOutgoingFlight
      rw [rootData.1, rootData.2.1, ← atEvent]
      congr 1
      ring
    rw [branchState]
    by_cases zero : u = 0
    · subst u
      simp only [zero_mul]
      apply truncated_not_other_enabled_of_unique_positions unique selected
      intro k
      simpa only [configurationFreeTransport, freeTransport_zero, Boltzmann.position] using
        position_configurationCollisionUpdate (certificate.trajectory c) p.1.1 p.1.2 k ω (ne_of_lt p.2)
    · have positive : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm zero)
      let t : ℝ≥0 := ⟨(c : ℝ) + u * ((b : ℝ) - c),
        add_nonneg c.property (mul_nonneg hu.1 (sub_nonneg.mpr rightGap.1.le))⟩
      have lower : c < t := by
        change (c : ℝ) < (c : ℝ) + u * ((b : ℝ) - c)
        nlinarith [mul_pos positive (sub_pos.mpr (show (c : ℝ) < (b : ℝ) from rightGap.1))]
      have upper : t ≤ b := by
        change (c : ℝ) + u * ((b : ℝ) - c) ≤ b
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.2)
          (sub_nonneg.mpr (show (c : ℝ) ≤ (b : ℝ) from rightGap.1.le))]
      have gap : CollisionFreeInterval ε certificate.trajectory c t := by
        refine ⟨lower, Set.disjoint_left.mpr ?_⟩
        intro s hs event
        exact afterNone s hs.1 (hs.2.le.trans upper) event
      have outgoing := forwardFreeTransport_eq_collisionUpdate_of_gap certificate.diameter_positive
        certificate.admissible certificate.freeFlightTrajectory gap collision
      have elapsed : (t : ℝ) - c = u * ((b : ℝ) - c) := by
        change (c : ℝ) + u * ((b : ℝ) - c) - c = u * ((b : ℝ) - c)
        ring
      rw [elapsed] at outgoing
      change certificate.trajectory t = configurationFreeTransport (u * ((b : ℝ) - c)) W at outgoing
      rw [← outgoing]
      have updated : ActualBackwardCollisionWord ε certificate.trajectory t (p :: word) :=
        .cons p ω gap collision (past c leftGap.1.le le_rfl)
      intro member
      exact afterNone t lower upper
        ((certificate.truncatedCollisionAt_iff_mem_enabledContactLocus updated).mpr
          (truncated_other_enabled_implies_enabled member))

end Boltzmann.HardSphere
