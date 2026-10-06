module

public import Boltzmann.HardSphere.AlexanderTruncatedWindowRecognition

/-!
# The open one-event source recognizes the actual truncated trajectory

Both directions of physical recognition are now explicit. The candidate
root is forced to be an actual collision by the exact incoming gate. A
least later event would contradict the updated-word outgoing exclusion.
Thus the endpoint formula and the updated physical history are conclusions.
The rule is never restarted at the left clock, and disabled contacts remain
transparent. The non-strict contact trigger is retained throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- The physical incoming branch has no enabled pair before its selected
root. Both orientations of the selected pair use strict root separation. -/
theorem alexanderTruncatedOneCollisionDomain_noEnabled_before
    {d N Λ Γ : ℕ} {ε T : ℝ} {word : List (AlexanderBackwardPair N)}
    {p : AlexanderBackwardPair N} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ alexanderTruncatedOneCollisionDomain ε T Λ Γ word p)
    {s : ℝ} (nonnegative : 0 ≤ s) (before : s < oneCollisionTime ε p.1.1 p.1.2 Z) :
    configurationFreeTransport s Z ∉ alexanderTruncatedEnabledContactLocus ε Λ Γ word := by
  intro member
  simp only [alexanderTruncatedEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq] at member
  obtain ⟨i, j, contact, scalar, gate⟩ := member
  by_cases selected : (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)
  · have separated := oneCollisionDomain_selected_separated_before domain.1 p.1.1 p.1.2 Z
      domain.2.2.1 s before
    rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ne_of_gt separated) contact.2
    · exact (ne_of_gt separated) (by simpa only [Boltzmann.position, dist_comm] using contact.2)
  · have positive : 0 < oneCollisionTime ε p.1.1 p.1.2 Z := domain.2.2.1.2.2.1
    have parameter : s / oneCollisionTime ε p.1.1 p.1.2 Z ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg nonnegative positive.le, (div_le_one positive).mpr before.le⟩
    have excluded := (domain.2.2.2.2 (s / oneCollisionTime ε p.1.1 p.1.2 Z) parameter).1
    have same : oneCollisionIncomingFlight ε p.1.1 p.1.2 Z
        (s / oneCollisionTime ε p.1.1 p.1.2 Z) = configurationFreeTransport s Z := by
      simp only [oneCollisionIncomingFlight, div_mul_cancel₀ _ positive.ne']
    rw [same] at excluded
    exact excluded (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, contact, scalar, gate, selected⟩⟩)

/-- The outgoing branch excludes enabled pairs for the UPDATED word.
The selected pair is strictly separating, even if its new gate is true. -/
theorem alexanderTruncatedOneCollisionDomain_noEnabled_after
    {d N Λ Γ : ℕ} {ε T : ℝ} {word : List (AlexanderBackwardPair N)}
    {p : AlexanderBackwardPair N} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ alexanderTruncatedOneCollisionDomain ε T Λ Γ word p)
    {s : ℝ} (positive : 0 < s) (before : s ≤ T - oneCollisionTime ε p.1.1 p.1.2 Z) :
    configurationFreeTransport s (configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε p.1.1 p.1.2 Z) Z) p.1.1 p.1.2
      (oneCollisionNormal ε p.1.1 p.1.2 Z)) ∉
        alexanderTruncatedEnabledContactLocus ε Λ Γ (p :: word) := by
  intro member
  simp only [alexanderTruncatedEnabledContactLocus, Set.mem_iUnion, Set.mem_ofPred_eq] at member
  obtain ⟨i, j, contact, scalar, gate⟩ := member
  by_cases selected : (i = p.1.1 ∧ j = p.1.2) ∨ (i = p.1.2 ∧ j = p.1.1)
  · have separated := oneCollisionDomain_selected_separated_after domain.1 p.1.1 p.1.2
      (ne_of_lt p.2) Z domain.2.2.1 s positive
    rcases selected with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (ne_of_gt separated) contact.2
    · exact (ne_of_gt separated) (by simpa only [Boltzmann.position, dist_comm] using contact.2)
  · have length : 0 < T - oneCollisionTime ε p.1.1 p.1.2 Z := sub_pos.mpr domain.2.2.1.2.2.2
    have parameter : s / (T - oneCollisionTime ε p.1.1 p.1.2 Z) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg positive.le length.le, (div_le_one length).mpr before⟩
    have excluded := (domain.2.2.2.2 (s / (T - oneCollisionTime ε p.1.1 p.1.2 Z)) parameter).2
    have same : oneCollisionOutgoingFlight ε T p.1.1 p.1.2 Z
        (s / (T - oneCollisionTime ε p.1.1 p.1.2 Z)) =
        configurationFreeTransport s (configurationCollisionUpdate
          (configurationFreeTransport (oneCollisionTime ε p.1.1 p.1.2 Z) Z) p.1.1 p.1.2
          (oneCollisionNormal ε p.1.1 p.1.2 Z)) := by
      simp only [oneCollisionOutgoingFlight, div_mul_cancel₀ _ length.ne']
    rw [same] at excluded
    exact excluded (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, contact, scalar, gate, selected⟩⟩)

/-- The incoming geometry forces the selected ACTUAL event and the same
earlier word at its incoming value. The displayed clock equality merely
locates the explicit root relative to the retained absolute left clock. -/
theorem ModifiedDynamicsCertificate.truncated_oneCollisionDomain_incoming
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a c b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word) (p : AlexanderBackwardPair N)
    (domain : certificate.trajectory a ∈ alexanderTruncatedOneCollisionDomain ε
      ((b : ℝ) - (a : ℝ)) Λ Γ word p)
    (clock : (c : ℝ) = (a : ℝ) + oneCollisionTime ε p.1.1 p.1.2 (certificate.trajectory a)) :
    (∀ t : ℝ≥0, a ≤ t → t < c → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t) ∧
      certificate.trajectory c = configurationFreeTransport
        (oneCollisionTime ε p.1.1 p.1.2 (certificate.trajectory a)) (certificate.trajectory a) ∧
      ActualBackwardCollisionWord ε certificate.trajectory c word ∧
      CollisionAtPair ε certificate.trajectory c p.1.1 p.1.2
        (oneCollisionNormal ε p.1.1 p.1.2 (certificate.trajectory a)) := by
  have ac : a < c := by
    have positive := domain.2.2.1.2.2.1
    change (a : ℝ) < (c : ℝ)
    linarith
  have excluded (t : ℝ≥0) (lower : a ≤ t) (before : t < c) :
      configurationFreeTransport ((t : ℝ) - (a : ℝ)) (certificate.trajectory a) ∉
        alexanderTruncatedEnabledContactLocus ε Λ Γ word := by
    apply alexanderTruncatedOneCollisionDomain_noEnabled_before domain
      (sub_nonneg.mpr (show (a : ℝ) ≤ (t : ℝ) from lower))
    have bound : (t : ℝ) < (c : ℝ) := before
    linarith
  have none := certificate.truncated_noCollision_before_of_noEnabled_before hΛ actual excluded
  have phase := forwardFreeTransport_eq_of_noCollisionWindow certificate.admissible
    certificate.freeFlightTrajectory ac.le none
  have elapsed : (c : ℝ) - (a : ℝ) =
      oneCollisionTime ε p.1.1 p.1.2 (certificate.trajectory a) := by linarith
  rw [elapsed] at phase
  have past := actual.extendObservation ac.le none
  have selected := oneCollisionDomain_precollisional domain.1 p.1.1 p.1.2
    (certificate.trajectory a) domain.2.2.1
  have precollision : PrecollisionalAt ε certificate.trajectory c p.1.1 p.1.2
      (oneCollisionNormal ε p.1.1 p.1.2 (certificate.trajectory a)) := by
    refine ⟨ne_of_lt p.2, ?_⟩
    rw [phase]
    exact selected.1
  have enabled := (alexanderTruncatedHistoryGoverningProperty_eq_true_iff certificate.admissible
    past p.1.1 p.1.2 (ne_of_lt p.2)).mpr domain.2.2.2.1
  obtain ⟨ν, event⟩ := (certificate.exists_collisionAtPair_iff c (ne_of_lt p.2)).mpr
    ⟨⟨_, precollision⟩, enabled⟩
  have normal : ν = oneCollisionNormal ε p.1.1 p.1.2 (certificate.trajectory a) :=
    contactAtNormal_normal_unique certificate.diameter_positive.ne'
      event.precollisional.2.1 precollision.2.1
  exact ⟨none, phase, past, by simpa only [normal] using event⟩

/-- The updated-word geometric exclusion rules out every later actual
event through the incoming observation, by the least physical event. -/
theorem ModifiedDynamicsCertificate.truncated_oneCollisionDomain_noCollision_after
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a c b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word) (p : AlexanderBackwardPair N)
    (domain : certificate.trajectory a ∈ alexanderTruncatedOneCollisionDomain ε
      ((b : ℝ) - (a : ℝ)) Λ Γ word p)
    (clock : (c : ℝ) = (a : ℝ) + oneCollisionTime ε p.1.1 p.1.2 (certificate.trajectory a)) :
    ∀ t : ℝ≥0, c < t → t ≤ b → ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory t := by
  classical
  have incoming := certificate.truncated_oneCollisionDomain_incoming hΛ actual p domain clock
  intro t after before collision
  have finite := (certificate.truncatedCollisionCount_le_without_exceptionalPremise hΛ).1
  let events := finite.toFinset.filter (fun u => c < u)
  have memberT : t ∈ events := Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr collision, after⟩
  have nonempty : events.Nonempty := ⟨t, memberT⟩
  let s := events.min' nonempty
  have member := Finset.mem_filter.mp (events.min'_mem nonempty)
  have event : Boltzmann.HardSphere.CollisionAt ε certificate.trajectory s :=
    finite.mem_toFinset.mp member.1
  have gap : CollisionFreeInterval ε certificate.trajectory c s := by
    refine ⟨member.2, Set.disjoint_left.mpr ?_⟩
    intro u between eventU
    exact (not_lt_of_ge (events.min'_le u
      (Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr eventU, between.1⟩))) between.2
  have past : ActualBackwardCollisionWord ε certificate.trajectory s (p :: word) :=
    .cons p _ gap incoming.2.2.2 incoming.2.2.1
  have atS := forwardFreeTransport_eq_collisionUpdate_of_gap certificate.diameter_positive
    certificate.admissible certificate.freeFlightTrajectory gap incoming.2.2.2
  rw [incoming.2.1] at atS
  have enabled := (certificate.truncatedCollisionAt_iff_mem_enabledContactLocus past).mp event
  rw [atS] at enabled
  apply alexanderTruncatedOneCollisionDomain_noEnabled_after domain
    (sub_pos.mpr (show (c : ℝ) < (s : ℝ) from member.2)) _ enabled
  have upper : (s : ℝ) ≤ (b : ℝ) := (events.min'_le t memberT).trans before
  linarith

/-- The actual one-event endpoint, updated exact history and terminal
noncollision are derived from membership of the geometric source alone.
The only earlier-word premise is the actual retained physical history. -/
theorem ModifiedDynamicsCertificate.truncated_oneCollisionDomain_recognizes_window
    {d N Λ Γ : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z)
    (hΛ : 1 ≤ Λ) {a b : ℝ≥0} {word : List (AlexanderBackwardPair N)}
    (actual : ActualBackwardCollisionWord ε certificate.trajectory a word) (p : AlexanderBackwardPair N)
    (domain : certificate.trajectory a ∈ alexanderTruncatedOneCollisionDomain ε
      ((b : ℝ) - (a : ℝ)) Λ Γ word p) :
    ActualBackwardCollisionWord ε certificate.trajectory b (p :: word) ∧
      ¬ Boltzmann.HardSphere.CollisionAt ε certificate.trajectory b ∧
      certificate.trajectory b = oneCollisionBranch ε ((b : ℝ) - (a : ℝ)) p.1.1 p.1.2
        (certificate.trajectory a) := by
  let c : ℝ≥0 := ⟨(a : ℝ) + oneCollisionTime ε p.1.1 p.1.2 (certificate.trajectory a),
    add_nonneg a.property domain.2.2.1.2.2.1.le⟩
  have clock : (c : ℝ) = (a : ℝ) +
      oneCollisionTime ε p.1.1 p.1.2 (certificate.trajectory a) := rfl
  have ac : a < c := by
    have positive := domain.2.2.1.2.2.1
    change (a : ℝ) < (c : ℝ)
    linarith
  have cb : c < b := by
    have bound := domain.2.2.1.2.2.2
    change (c : ℝ) < (b : ℝ)
    linarith
  have incoming := certificate.truncated_oneCollisionDomain_incoming hΛ actual p domain clock
  have none := certificate.truncated_oneCollisionDomain_noCollision_after hΛ actual p domain clock
  have leftGap : CollisionFreeInterval ε certificate.trajectory a c :=
    ⟨ac, Set.disjoint_left.mpr (fun t ht event => incoming.1 t ht.1.le ht.2 event)⟩
  have rightGap : CollisionFreeInterval ε certificate.trajectory c b :=
    ⟨cb, Set.disjoint_left.mpr (fun t ht event => none t ht.1 ht.2.le event)⟩
  refine ⟨.cons p _ rightGap incoming.2.2.2 incoming.2.2.1, none b cb le_rfl, ?_⟩
  exact (oneCollisionBranch_eq_actual_of_isolated_collision certificate.diameter_positive
    certificate.admissible certificate.freeFlightTrajectory leftGap rightGap
    (incoming.1 a le_rfl ac) incoming.2.2.2).symm

end Boltzmann.HardSphere
