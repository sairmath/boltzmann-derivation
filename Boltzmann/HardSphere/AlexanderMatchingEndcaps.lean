module

public import Boltzmann.HardSphere.AlexanderMatchingLocalInterval
public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionEndcaps
public import Boltzmann.HardSphere.AlexanderOriginalLocalTimeTranslation

/-!
# Genuine free endcaps for the same matching candidate

Every selected root lies strictly between the genuine endpoints. Finiteness
of the edge set gives simultaneous incoming and outgoing neighborhoods of
the two endpoint times, without sorting roots or requiring them distinct.
The endpoint map is an explicit coordinate assembly of the existing actual
one-collision branches; unused labels are transported only once.

The genuine endpoint phases are strictly separated. Their compact free
windows, intersected with the proved actual trajectory germs, provide
closed free endcaps. Existing literal local laws and actual time translation
then extend the SAME matchingRealCandidate to an open interval containing
its complete closed horizon. No global future, no-simultaneity, or
realization certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The exact finite matching endpoint on the common clock. A selected
label uses its own edge's existing one-collision branch at time `T`;
unused labels have one free transport of duration `T`. This is not a
composition that transports unrelated particles repeatedly. -/
def matchingChronologyEndpoint {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N) :
    Boltzmann.Configuration d N := by
  classical
  exact fun k => if hasEdge : ∃ e, M.Contains e k then
      oneCollisionBranch ε T (M.left (Classical.choose hasEdge))
        (M.right (Classical.choose hasEdge)) Z k
      else configurationFreeTransport T Z k

private theorem pairCandidate_terminal_of_pairDomain
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hε : 0 < ε) (hij : i ≠ j) (pairDomain : Z ∈ oneCollisionDomain ε T i j) :
    oneCollisionRealCandidate ε i j Z T = oneCollisionBranch ε T i j Z := by
  rw [oneCollisionRealCandidate_eq_outgoing ε i j Z pairDomain.2.2.2]
  have selected := oneCollisionDomain_precollisional hε i j Z pairDomain
  exact (oneCollisionBranch_eq_of_strictContact hε Z i j hij
    (oneCollisionNormal ε i j Z) selected.1.1 selected.2
    pairDomain.2.2.1 pairDomain.2.2.2).symm

/-- All selected edges are still incoming on one genuine two-sided
neighborhood of zero. Finiteness supplies a single neighborhood even
when several actual root times coincide. -/
theorem matchingRealCandidate_eventuallyEq_initialFreeTransport
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    matchingRealCandidate ε M Z =ᶠ[𝓝 (0 : ℝ)]
      (fun s => configurationFreeTransport s Z) := by
  have incoming : ∀ᶠ s : ℝ in 𝓝 0,
      ∀ e, s < oneCollisionTime ε (M.left e) (M.right e) Z :=
    Filter.eventually_all.mpr fun e => Iio_mem_nhds (member.2.2.1 e).2.2.1
  filter_upwards [incoming] with s hs
  funext k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    rw [matchingRealCandidate_apply_of_contains ε M Z s e k contains,
      oneCollisionRealCandidate_eq_incoming ε (M.left e) (M.right e) Z (hs e).le]
  · exact matchingRealCandidate_apply_unused ε M Z s k (not_exists.mp hasEdge)

/-- The same matching trajectory begins at the supplied literal phase. -/
theorem matchingRealCandidate_initial
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    matchingRealCandidate ε M Z 0 = Z := by
  calc
    matchingRealCandidate ε M Z 0 = configurationFreeTransport 0 Z :=
      (matchingRealCandidate_eventuallyEq_initialFreeTransport member).eq_of_nhds
    _ = Z := by
      funext k
      exact freeTransport_zero (Z k)

/-- The terminal value is exactly the coordinate-assembled existing
physical branch endpoint. Every selected event remains strictly before
`T`, and no incoming contact is silently replaced by an outgoing value. -/
theorem matchingRealCandidate_terminal
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    matchingRealCandidate ε M Z T = matchingChronologyEndpoint ε T M Z := by
  classical
  funext k
  unfold matchingChronologyEndpoint
  split_ifs with hasEdge
  · let e := Classical.choose hasEdge
    have contains : M.Contains e k := Classical.choose_spec hasEdge
    rw [matchingRealCandidate_apply_of_contains ε M Z T e k contains,
      pairCandidate_terminal_of_pairDomain member.1 (M.left_ne_right e) (member.2.2.1 e)]
  · exact matchingRealCandidate_apply_unused ε M Z T k (not_exists.mp hasEdge)

private theorem matchingCandidate_eq_terminalFreeTransport
    {d N m : ℕ} {ε T s : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (after : ∀ e, oneCollisionTime ε (M.left e) (M.right e) Z < s) :
    matchingRealCandidate ε M Z s =
      configurationFreeTransport (s - T) (matchingChronologyEndpoint ε T M Z) := by
  rw [← matchingRealCandidate_terminal member]
  funext k
  change matchingRealCandidate ε M Z s k =
    freeTransport (s - T) (matchingRealCandidate ε M Z T k)
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    rw [matchingRealCandidate_apply_of_contains ε M Z s e k contains,
      matchingRealCandidate_apply_of_contains ε M Z T e k contains,
      oneCollisionRealCandidate_eq_outgoing ε (M.left e) (M.right e) Z (after e),
      oneCollisionRealCandidate_eq_outgoing ε (M.left e) (M.right e) Z
        (member.2.2.1 e).2.2.2]
    change freeTransport (s - oneCollisionTime ε (M.left e) (M.right e) Z)
        (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) Z k) =
      freeTransport (s - T) (freeTransport (T - oneCollisionTime ε (M.left e) (M.right e) Z)
        (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) Z k))
    rw [← freeTransport_add]
    congr 1
    ring
  · have unused := not_exists.mp hasEdge
    rw [matchingRealCandidate_apply_unused ε M Z s k unused,
      matchingRealCandidate_apply_unused ε M Z T k unused]
    change freeTransport s (Z k) = freeTransport (s - T) (freeTransport T (Z k))
    rw [← freeTransport_add, sub_add_cancel]

/-- All selected roots are behind one genuine two-sided neighborhood
of `T`. On that neighborhood the same trajectory is the actual terminal
phase's free flight with signed elapsed time `s - T`. -/
theorem matchingRealCandidate_eventuallyEq_terminalFreeTransport
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    matchingRealCandidate ε M Z =ᶠ[𝓝 T]
      (fun s => configurationFreeTransport (s - T) (matchingChronologyEndpoint ε T M Z)) := by
  have outgoing : ∀ᶠ s : ℝ in 𝓝 T,
      ∀ e, oneCollisionTime ε (M.left e) (M.right e) Z < s :=
    Filter.eventually_all.mpr fun e => Ioi_mem_nhds (member.2.2.1 e).2.2.2
  filter_upwards [outgoing] with s hs
  exact matchingCandidate_eq_terminalFreeTransport member hs

/-- The literal initial phase is strictly separated for every distinct
pair. Selected contacts cannot occur at zero because their roots are
strictly positive; all other pairs satisfy the compact strict tests. -/
theorem matchingChronologyDomain_strictSeparation_initial
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1 := by
  intro i j distinct
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, member.2.1.le⟩
  have separated := matchingChronologyDomain_nonoverlap member ht i j distinct
  have noContact : dist (matchingRealCandidate ε M Z 0 i).1
      (matchingRealCandidate ε M Z 0 j).1 ≠ ε := by
    intro contact
    obtain ⟨e, _pair, atRoot⟩ :=
      (matchingChronologyDomain_contact_iff member ht i j distinct).mp contact
    exact (ne_of_gt (member.2.2.1 e).2.2.1) atRoot.symm
  have strict : ε < dist (matchingRealCandidate ε M Z 0 i).1
      (matchingRealCandidate ε M Z 0 j).1 :=
    lt_of_le_of_ne separated noContact.symm
  simpa only [matchingRealCandidate_initial member] using strict

/-- The exact terminal branch phase is strictly separated. Every
selected root is strictly before `T`; no ordering among those roots is
needed, and no terminal incoming collision is discarded. -/
theorem matchingChronologyDomain_strictSeparation_terminal
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    ∀ i j : Fin N, i ≠ j →
      ε < dist (matchingChronologyEndpoint ε T M Z i).1
        (matchingChronologyEndpoint ε T M Z j).1 := by
  intro i j distinct
  have ht : T ∈ Icc (0 : ℝ) T := ⟨member.2.1.le, le_rfl⟩
  have separated := matchingChronologyDomain_nonoverlap member ht i j distinct
  have noContact : dist (matchingRealCandidate ε M Z T i).1
      (matchingRealCandidate ε M Z T j).1 ≠ ε := by
    intro contact
    obtain ⟨e, _pair, atRoot⟩ :=
      (matchingChronologyDomain_contact_iff member ht i j distinct).mp contact
    exact (ne_of_gt (member.2.2.1 e).2.2.2) atRoot
  have strict : ε < dist (matchingRealCandidate ε M Z T i).1
      (matchingRealCandidate ε M Z T j).1 :=
    lt_of_le_of_ne separated noContact.symm
  simpa only [matchingRealCandidate_terminal member] using strict

/-- Two positive closed free endcaps are constructed from strict endpoint
geometry and the actual endpoint germs. Empty matching still requires
its all-particle free-window domain; no minimum of an empty root set is used. -/
theorem matchingRealCandidate_freeEndcaps
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
      Z ∈ originalZeroCollisionRealWindowDomain d N ε (-r₀) r₀ ∧
      matchingChronologyEndpoint ε T M Z ∈
        originalZeroCollisionRealWindowDomain d N ε (-r₁) r₁ ∧
      Set.EqOn (matchingRealCandidate ε M Z)
        (fun s => configurationFreeTransport s Z) (Icc (-r₀) r₀) ∧
      Set.EqOn (matchingRealCandidate ε M Z)
        (fun s => configurationFreeTransport (s - T) (matchingChronologyEndpoint ε T M Z))
        (Icc (T - r₁) (T + r₁)) := by
  obtain ⟨a, pa, initialFree⟩ := exists_zeroCollisionRealWindow_of_strictSeparation
    (matchingChronologyDomain_strictSeparation_initial member)
  obtain ⟨b, pb, terminalFree⟩ := exists_zeroCollisionRealWindow_of_strictSeparation
    (matchingChronologyDomain_strictSeparation_terminal member)
  obtain ⟨u, pu, initialBall⟩ := Metric.mem_nhds_iff.mp
    (matchingRealCandidate_eventuallyEq_initialFreeTransport member)
  obtain ⟨v, pv, terminalBall⟩ := Metric.mem_nhds_iff.mp
    (matchingRealCandidate_eventuallyEq_terminalFreeTransport member)
  let r₀ := min a (u / 2)
  let r₁ := min b (v / 2)
  have p₀ : 0 < r₀ := lt_min pa (half_pos pu)
  have p₁ : 0 < r₁ := lt_min pb (half_pos pv)
  have small₀ : r₀ ≤ a := min_le_left _ _
  have small₁ : r₁ ≤ b := min_le_left _ _
  refine ⟨r₀, r₁, p₀, p₁, ?_, ?_, ?_, ?_⟩
  · intro s hs i j distinct
    apply initialFree s ?_ i j distinct
    constructor
    · linarith only [small₀, hs.1]
    · exact hs.2.trans small₀
  · intro s hs i j distinct
    apply terminalFree s ?_ i j distinct
    constructor
    · linarith only [small₁, hs.1]
    · exact hs.2.trans small₁
  · intro s hs
    apply initialBall
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq, sub_zero]
    have bound : |s| ≤ r₀ := abs_le.mpr hs
    exact (bound.trans (min_le_right _ _)).trans_lt (half_lt_self pu)
  · intro s hs
    apply terminalBall
    apply Metric.mem_ball.mpr
    rw [Real.dist_eq]
    have bound : |s - T| ≤ r₁ := by
      apply abs_le.mpr
      constructor <;> linarith only [hs.1, hs.2]
    exact (bound.trans (min_le_right _ _)).trans_lt (half_lt_self pv)

/-- The same candidate satisfies the genuine local laws on both endpoint
neighborhoods. Time translation is the already proved transport of all
primitive local laws, not an assumed global extension. -/
theorem matchingRealCandidate_original_endcaps
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε
        (matchingRealCandidate ε M Z) (-r₀) r₀ ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε
        (matchingRealCandidate ε M Z) (T - r₁) (T + r₁) := by
  obtain ⟨r₀, r₁, p₀, p₁, initialFree, terminalFree, initialEq, terminalEq⟩ :=
    matchingRealCandidate_freeEndcaps member
  refine ⟨r₀, r₁, p₀, p₁, ?_, ?_⟩
  · have free := originalOnOpenInterval_configurationFreeTransport_of_realWindow member.1
      (show -r₀ < r₀ by linarith) initialFree
    exact free.congr (fun _ hs => initialEq ⟨hs.1.le, hs.2.le⟩)
  · have freeBase := originalOnOpenInterval_configurationFreeTransport_of_realWindow member.1
      (show -r₁ < r₁ by linarith) terminalFree
    have free : OriginalHardSphereTrajectoryOnOpenInterval ε
        (fun s => configurationFreeTransport (s - T) (matchingChronologyEndpoint ε T M Z))
        (T - r₁) (T + r₁) := by
      simpa only [sub_eq_add_neg, neg_neg, add_comm] using freeBase.translateTime (-T)
    exact free.congr (fun _ hs => terminalEq ⟨hs.1.le, hs.2.le⟩)

/-- The SAME matchingRealCandidate is genuinely original on an open real
interval containing the complete closed horizon. Actual free endcaps,
not a global-future or no-simultaneity premise, supply the extension. -/
theorem matchingRealCandidate_original_neighborhood_closedHorizon
    {d N m : ℕ} {ε T : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M) :
    ∃ a b : ℝ, a < 0 ∧ T < b ∧ Icc (0 : ℝ) T ⊆ Ioo a b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε (matchingRealCandidate ε M Z) a b := by
  obtain ⟨r₀, r₁, p₀, p₁, initial, terminal⟩ := matchingRealCandidate_original_endcaps member
  have interior := originalOnOpenInterval_matchingRealCandidate member
  have hab : -r₀ < T + r₁ := by linarith only [p₀, p₁, member.2.1]
  refine ⟨-r₀, T + r₁, neg_neg_of_pos p₀, lt_add_of_pos_right T p₁, ?_, ?_⟩
  · intro s hs
    constructor <;> linarith only [p₀, p₁, hs.1, hs.2]
  · apply originalOnOpenInterval_of_local_realizations hab
    intro s hs
    by_cases positive : 0 < s
    · by_cases before : s < T
      · exact ⟨0, T, matchingRealCandidate ε M Z, ⟨positive, before⟩,
          interior, Filter.EventuallyEq.rfl⟩
      · refine ⟨T - r₁, T + r₁, matchingRealCandidate ε M Z,
          ⟨?_, hs.2⟩, terminal, Filter.EventuallyEq.rfl⟩
        have after : T ≤ s := le_of_not_gt before
        linarith only [p₁, after]
    · refine ⟨-r₀, r₀, matchingRealCandidate ε M Z,
        ⟨hs.1, ?_⟩, initial, Filter.EventuallyEq.rfl⟩
      have nonpositive : s ≤ 0 := le_of_not_gt positive
      exact nonpositive.trans_lt p₀

end Boltzmann.HardSphere
