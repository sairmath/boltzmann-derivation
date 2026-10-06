module

public import Boltzmann.HardSphere.AlexanderOriginalLocalInterval
public import Boltzmann.HardSphere.AlexanderOriginalChronologyComparison

/-!
# Constructing a literal one-collision path on an open real interval

The candidate is free transport up to and including the actual smaller
collision root. Strictly after that root it is the free transport of the
actual elastic update at the actual oriented normal. Thus the value at the
collision is incoming, never silently replaced by the outgoing value.

The existing full one-collision chronology domain supplies geometric
separation on both complete flight pieces. Here that domain is used to
construct the primitive original laws on `(0,T)`, not merely to compare a
candidate with a separately assumed globally original trajectory. The two
selected velocity discontinuities are proved from the genuine right limits
and the nonzero elastic velocity changes. Other particles remain on their
literal unchanged free flights. Both orientations of the selected pair are
retained in the geometric contact-trigger proof.

No global original existence or future regularity is assumed. Extension
past the two free endpoints, finite-word gluing and matching simultaneous
collision blocks remain separate constructive tasks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The actual full outgoing state at the selected smaller root. -/
def oneCollisionRealCandidatePostState {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  configurationCollisionUpdate
    (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
    (oneCollisionNormal ε i j Z)

/-- The literal real-time single-collision candidate. Its value at the
root belongs to the incoming branch; the outgoing branch uses `t > τ`. -/
def oneCollisionRealCandidate {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) (t : ℝ) : Boltzmann.Configuration d N :=
  if t ≤ oneCollisionTime ε i j Z then configurationFreeTransport t Z
  else configurationFreeTransport (t - oneCollisionTime ε i j Z)
    (oneCollisionRealCandidatePostState ε i j Z)

/-- Exact incoming formula, retaining the contact endpoint. -/
theorem oneCollisionRealCandidate_eq_incoming
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (before : t ≤ oneCollisionTime ε i j Z) :
    oneCollisionRealCandidate ε i j Z t = configurationFreeTransport t Z := by
  simp only [oneCollisionRealCandidate, ite_eq_left before]

/-- Exact outgoing formula, only at strictly later times. -/
theorem oneCollisionRealCandidate_eq_outgoing
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (after : oneCollisionTime ε i j Z < t) :
    oneCollisionRealCandidate ε i j Z t =
      configurationFreeTransport (t - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z) := by
  simp only [oneCollisionRealCandidate, ite_eq_right (not_le.mpr after)]

/-- At the root, the literal candidate is exactly the incoming contact state. -/
theorem oneCollisionRealCandidate_at_root
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N) :
    oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) =
      configurationFreeTransport (oneCollisionTime ε i j Z) Z :=
  oneCollisionRealCandidate_eq_incoming ε i j Z le_rfl

/-- Every nonparticipant has its actual unchanged free-flight phase,
including at the selected collision and on both of its sides. -/
theorem oneCollisionRealCandidate_apply_other
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (k : Fin N) (notFirst : k ≠ i) (notSecond : k ≠ j) (t : ℝ) :
    oneCollisionRealCandidate ε i j Z t k = configurationFreeTransport t Z k := by
  unfold oneCollisionRealCandidate
  split_ifs with before
  · rfl
  · simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_other _ _ _ _ _ notFirst notSecond,
      ← freeTransport_add, sub_add_cancel]

private theorem candidate_eventuallyEq_incoming
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (before : t < oneCollisionTime ε i j Z) :
    oneCollisionRealCandidate ε i j Z =ᶠ[𝓝 t]
      (fun s => configurationFreeTransport s Z) := by
  filter_upwards [Iio_mem_nhds before] with s hs
  exact oneCollisionRealCandidate_eq_incoming ε i j Z hs.le

private theorem candidate_eventuallyEq_outgoing
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (after : oneCollisionTime ε i j Z < t) :
    oneCollisionRealCandidate ε i j Z =ᶠ[𝓝 t]
      (fun s => configurationFreeTransport (s - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z)) := by
  filter_upwards [Ioi_mem_nhds after] with s hs
  exact oneCollisionRealCandidate_eq_outgoing ε i j Z hs

private theorem candidate_continuousAt_of_ne_root
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    {t : ℝ} (notRoot : t ≠ oneCollisionTime ε i j Z) :
    ContinuousAt (oneCollisionRealCandidate ε i j Z) t := by
  rcases lt_or_gt_of_ne notRoot with before | after
  · apply ContinuousAt.congr_of_eventuallyEq
      (g := oneCollisionRealCandidate ε i j Z)
      (f := fun s => configurationFreeTransport s Z)
    · unfold configurationFreeTransport freeTransport
      fun_prop
    · exact candidate_eventuallyEq_incoming ε i j Z before
  · apply ContinuousAt.congr_of_eventuallyEq
      (g := oneCollisionRealCandidate ε i j Z)
      (f := fun s => configurationFreeTransport (s - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z))
    · unfold configurationFreeTransport freeTransport
      fun_prop
    · exact candidate_eventuallyEq_outgoing ε i j Z after

/-- The genuine incoming full-configuration left limit at the root. -/
theorem oneCollisionRealCandidate_tendsto_left
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N) :
    Tendsto (oneCollisionRealCandidate ε i j Z)
      (𝓝[≤] (oneCollisionTime ε i j Z))
      (𝓝 (configurationFreeTransport (oneCollisionTime ε i j Z) Z)) := by
  have equal : oneCollisionRealCandidate ε i j Z =ᶠ[𝓝[≤] (oneCollisionTime ε i j Z)]
      (fun s => configurationFreeTransport s Z) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact oneCollisionRealCandidate_eq_incoming ε i j Z hs
  apply (tendsto_congr' equal).mpr
  exact (show Continuous (fun s : ℝ => configurationFreeTransport s Z) by
    unfold configurationFreeTransport freeTransport
    fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The genuine strict-right full-configuration limit is the actual
elastic update. No right-continuity of the incoming representative is asserted. -/
theorem oneCollisionRealCandidate_tendsto_right
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N) :
    Tendsto (oneCollisionRealCandidate ε i j Z)
      (𝓝[>] (oneCollisionTime ε i j Z))
      (𝓝 (oneCollisionRealCandidatePostState ε i j Z)) := by
  have equal : oneCollisionRealCandidate ε i j Z =ᶠ[𝓝[>] (oneCollisionTime ε i j Z)]
      (fun s => configurationFreeTransport (s - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact oneCollisionRealCandidate_eq_outgoing ε i j Z hs
  apply (tendsto_congr' equal).mpr
  have limit : Tendsto
      (fun s : ℝ => configurationFreeTransport (s - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z))
      (𝓝[>] (oneCollisionTime ε i j Z))
      (𝓝 (configurationFreeTransport (oneCollisionTime ε i j Z - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z))) :=
    (show Continuous (fun s : ℝ =>
        configurationFreeTransport (s - oneCollisionTime ε i j Z)
          (oneCollisionRealCandidatePostState ε i j Z)) by
      unfold configurationFreeTransport freeTransport
      fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have zero : configurationFreeTransport
      (oneCollisionTime ε i j Z - oneCollisionTime ε i j Z)
      (oneCollisionRealCandidatePostState ε i j Z) =
        oneCollisionRealCandidatePostState ε i j Z := by
    rw [sub_self]
    funext k
    exact freeTransport_zero (oneCollisionRealCandidatePostState ε i j Z k)
  rw [zero] at limit
  exact limit

private theorem candidate_position_continuous
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (distinct : i ≠ j)
    (Z : Boltzmann.Configuration d N) (k : Fin N) :
    Continuous (fun t => (oneCollisionRealCandidate ε i j Z t k).1) := by
  have incoming : Continuous (fun t : ℝ => (configurationFreeTransport t Z k).1) := by
    unfold configurationFreeTransport freeTransport
    fun_prop
  have outgoing : Continuous (fun t : ℝ =>
      (configurationFreeTransport (t - oneCollisionTime ε i j Z)
        (oneCollisionRealCandidatePostState ε i j Z) k).1) := by
    unfold configurationFreeTransport freeTransport
    fun_prop
  have glue : ∀ t : ℝ, t = oneCollisionTime ε i j Z →
      (configurationFreeTransport t Z k).1 =
        (configurationFreeTransport (t - oneCollisionTime ε i j Z)
          (oneCollisionRealCandidatePostState ε i j Z) k).1 := by
    rintro t rfl
    simp only [sub_self, configurationFreeTransport, freeTransport_zero]
    exact (position_configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j k
      (oneCollisionNormal ε i j Z) distinct).symm
  have piecewise := incoming.if_le outgoing continuous_id continuous_const glue
  apply piecewise.congr
  intro t
  by_cases before : t ≤ oneCollisionTime ε i j Z
  · simp only [id_eq, oneCollisionRealCandidate, ite_eq_left before]
  · simp only [id_eq, oneCollisionRealCandidate, ite_eq_right before]

private theorem candidate_velocity_leftContinuous
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (k : Fin N) (t : ℝ) :
    ContinuousWithinAt (fun s => (oneCollisionRealCandidate ε i j Z s k).2) (Iic t) t := by
  by_cases atRoot : t = oneCollisionTime ε i j Z
  · subst t
    have limit := continuous_snd.continuousAt.tendsto.comp
      ((oneCollisionRealCandidate_tendsto_left ε i j Z).apply_nhds k)
    change Tendsto (fun s => (oneCollisionRealCandidate ε i j Z s k).2)
      (𝓝[≤] (oneCollisionTime ε i j Z))
      (𝓝 (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) k).2)
    rw [oneCollisionRealCandidate_at_root]
    simpa only [Function.comp_def] using limit
  · exact ((continuousAt_pi.mp
      (candidate_continuousAt_of_ne_root ε i j Z atRoot)) k).snd.continuousWithinAt

private theorem candidate_hasDerivAt_of_ne_root
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (k : Fin N) {t : ℝ} (notRoot : t ≠ oneCollisionTime ε i j Z) :
    HasDerivAt (fun s => oneCollisionRealCandidate ε i j Z s k)
      ((oneCollisionRealCandidate ε i j Z t k).2, 0) t := by
  rcases lt_or_gt_of_ne notRoot with before | after
  · rw [oneCollisionRealCandidate_eq_incoming ε i j Z before.le]
    apply (hasDerivAt_configurationFreeTransport_time_apply Z k t).congr_of_eventuallyEq
    filter_upwards [candidate_eventuallyEq_incoming ε i j Z before] with s hs
    exact congrFun hs k
  · rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
    have elapsed : HasDerivAt (fun s : ℝ => s - oneCollisionTime ε i j Z) 1 t :=
      (hasDerivAt_id t).sub_const _
    have derivative :=
      (hasDerivAt_configurationFreeTransport_time_apply
        (oneCollisionRealCandidatePostState ε i j Z) k (t - oneCollisionTime ε i j Z)).scomp
          t elapsed
    simp only [one_smul] at derivative
    apply derivative.congr_of_eventuallyEq
    filter_upwards [candidate_eventuallyEq_outgoing ε i j Z after] with s hs
    exact congrFun hs k

private theorem candidate_selected_velocity_changes
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    (oneCollisionRealCandidatePostState ε i j Z i).2 ≠ (Z i).2 ∧
      (oneCollisionRealCandidatePostState ε i j Z j).2 ≠ (Z j).2 := by
  have selected := oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1
  have normalNonzero : oneCollisionNormal ε i j Z ≠ 0 := by
    intro zero
    have unit := selected.1.1.2
    simp only [zero, norm_zero] at unit
    exact zero_ne_one unit
  have jump : collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
      oneCollisionNormal ε i j Z ≠ 0 :=
    smul_ne_zero (ne_of_lt selected.2) normalNonzero
  constructor
  · intro unchanged
    rw [oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_first _ _ _ _ hZ.2.1] at unchanged
    change (Z i).2 -
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
        oneCollisionNormal ε i j Z = (Z i).2 at unchanged
    apply jump
    have rearranged := congrArg (fun v : Boltzmann.Velocity d => (Z i).2 - v) unchanged
    simpa only [sub_sub_cancel, sub_self] using rearranged
  · intro unchanged
    rw [oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_second] at unchanged
    change (Z j).2 +
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) •
        oneCollisionNormal ε i j Z = (Z j).2 at unchanged
    apply jump
    exact add_left_cancel (unchanged.trans (add_zero (Z j).2).symm)

private theorem candidate_selected_discontinuous
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    (¬ ContinuousAt (fun s => (oneCollisionRealCandidate ε i j Z s i).2)
      (oneCollisionTime ε i j Z)) ∧
      (¬ ContinuousAt (fun s => (oneCollisionRealCandidate ε i j Z s j).2)
        (oneCollisionTime ε i j Z)) := by
  have changed := candidate_selected_velocity_changes hZ
  have right (k : Fin N) : Tendsto
      (fun s => (oneCollisionRealCandidate ε i j Z s k).2)
      (𝓝[>] (oneCollisionTime ε i j Z))
      (𝓝 (oneCollisionRealCandidatePostState ε i j Z k).2) :=
    continuous_snd.continuousAt.tendsto.comp
      ((oneCollisionRealCandidate_tendsto_right ε i j Z).apply_nhds k)
  constructor
  · intro continuous
    have equal := tendsto_nhds_unique (right i)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
    apply changed.1
    simpa only [oneCollisionRealCandidate_at_root, configurationFreeTransport,
      freeTransport_velocity] using equal
  · intro continuous
    have equal := tendsto_nhds_unique (right j)
      (continuous.tendsto.mono_left nhdsWithin_le_nhds)
    apply changed.2
    simpa only [oneCollisionRealCandidate_at_root, configurationFreeTransport,
      freeTransport_velocity] using equal

/-- Actual real-time collision witnesses retain unordered pair symmetry,
with the oriented normal reversed and the genuine outgoing pair swapped. -/
theorem RealTimeOriginalCollisionAtPair.swap
    {d N : ℕ} {ε t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : RealTimeOriginalCollisionAtPair ε Γ t i j ω) :
    RealTimeOriginalCollisionAtPair ε Γ t j i (-ω) where
  distinct := collision.distinct.symm
  contact := contactAtNormal_swap_neg collision.contact
  firstDiscontinuous := collision.secondDiscontinuous
  secondDiscontinuous := collision.firstDiscontinuous
  outgoing := by
    rw [phaseCollisionMap_swap_neg]
    exact continuous_swap.continuousAt.tendsto.comp collision.outgoing

/-- The constructed candidate has a genuine original collision at its
actual root: contact, both velocity jumps, and the actual reflected right
limit have all been derived, not assumed in a realization certificate. -/
theorem oneCollisionRealCandidate_selectedCollision
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    RealTimeOriginalCollisionAtPair ε (oneCollisionRealCandidate ε i j Z)
      (oneCollisionTime ε i j Z) i j (oneCollisionNormal ε i j Z) where
  distinct := hZ.2.1
  contact := by
    rw [oneCollisionRealCandidate_at_root]
    exact (oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1).1.1
  firstDiscontinuous := (candidate_selected_discontinuous hZ).1
  secondDiscontinuous := (candidate_selected_discontinuous hZ).2
  outgoing := by
    have pair := ((oneCollisionRealCandidate_tendsto_right ε i j Z).apply_nhds i).prodMk_nhds
      ((oneCollisionRealCandidate_tendsto_right ε i j Z).apply_nhds j)
    simpa only [oneCollisionRealCandidate_at_root, oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_first _ _ _ _ hZ.2.1,
      configurationCollisionUpdate_apply_second, Prod.eta] using pair

private theorem candidate_strictSeparation_of_ne_root
    {d N : ℕ} {ε T t : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    (ht : t ∈ Icc (0 : ℝ) T) (notRoot : t ≠ oneCollisionTime ε i j Z)
    (k l : Fin N) (distinct : k ≠ l) :
    ε < dist (oneCollisionRealCandidate ε i j Z t k).1
      (oneCollisionRealCandidate ε i j Z t l).1 := by
  rcases lt_or_gt_of_ne notRoot with before | after
  · rw [oneCollisionRealCandidate_eq_incoming ε i j Z before.le]
    exact oneCollisionChronologyDomain_separated_incoming hZ ht.1 before k l distinct
  · rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after]
    exact oneCollisionChronologyDomain_separated_outgoing hZ (sub_pos.mpr after)
      (sub_le_sub_right ht.2 _) k l distinct

private theorem candidate_otherPair_separated_at_root
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    (k l : Fin N) (distinct : k ≠ l)
    (other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))) :
    ε < dist (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) k).1
      (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) l).1 := by
  have separated := (hZ.2.2.2.2 k l distinct other 1 ⟨zero_le_one, le_rfl⟩).1
  simpa only [oneCollisionRealCandidate_at_root, oneCollisionIncomingFlight, one_mul]
    using separated

private theorem candidate_nonoverlap
    {d N : ℕ} {ε T t : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    (ht : t ∈ Icc (0 : ℝ) T) :
    Boltzmann.Nonoverlap ε (oneCollisionRealCandidate ε i j Z t) := by
  intro k l distinct
  by_cases atRoot : t = oneCollisionTime ε i j Z
  · subst t
    by_cases selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
    · have distance := contactAtNormal_dist hZ.1.le
        (oneCollisionRealCandidate_selectedCollision hZ).contact
      change ε ≤ dist (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) k).1
        (oneCollisionRealCandidate ε i j Z (oneCollisionTime ε i j Z) l).1
      rcases selected with ⟨first, second⟩ | ⟨first, second⟩
      · rw [first, second]
        exact distance.ge
      · rw [first, second, dist_comm]
        exact distance.ge
    · exact (candidate_otherPair_separated_at_root hZ k l distinct selected).le
  · exact (candidate_strictSeparation_of_ne_root hZ ht atRoot k l distinct).le

private theorem candidate_contact_is_collision
    {d N : ℕ} {ε T t : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    (ht : t ∈ Icc (0 : ℝ) T) {k l : Fin N} {ν : Boltzmann.Velocity d}
    (distinct : k ≠ l)
    (contact : ContactAtNormal ε (oneCollisionRealCandidate ε i j Z t k).1
      (oneCollisionRealCandidate ε i j Z t l).1 ν) :
    RealTimeOriginalCollisionAtPair ε (oneCollisionRealCandidate ε i j Z) t k l ν := by
  have atRoot : t = oneCollisionTime ε i j Z := by
    by_contra notRoot
    exact (ne_of_gt (candidate_strictSeparation_of_ne_root hZ ht notRoot k l distinct))
      (contactAtNormal_dist hZ.1.le contact)
  subst t
  have selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
    by_contra other
    exact (ne_of_gt (candidate_otherPair_separated_at_root hZ k l distinct other))
      (contactAtNormal_dist hZ.1.le contact)
  have actual := oneCollisionRealCandidate_selectedCollision hZ
  rcases selected with ⟨first, second⟩ | ⟨first, second⟩
  · subst k
    subst l
    have normal : ν = oneCollisionNormal ε i j Z :=
      contactAtNormal_normal_unique hZ.1.ne' contact actual.contact
    subst ν
    exact actual
  · subst k
    subst l
    have normal : ν = -(oneCollisionNormal ε i j Z) :=
      contactAtNormal_normal_unique hZ.1.ne' contact actual.swap.contact
    subst ν
    exact actual.swap

private theorem candidate_collision_iff_discontinuous
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) (k : Fin N) (t : ℝ) :
    RealTimeOriginalParticleCollisionAt ε (oneCollisionRealCandidate ε i j Z) k t ↔
      ¬ ContinuousAt (fun s => (oneCollisionRealCandidate ε i j Z s k).2) t := by
  constructor
  · rintro ⟨l, ν, collision⟩
    exact collision.firstDiscontinuous
  · intro discontinuous
    by_cases atRoot : t = oneCollisionTime ε i j Z
    · subst t
      have actual := oneCollisionRealCandidate_selectedCollision hZ
      by_cases first : k = i
      · subst k
        exact ⟨j, oneCollisionNormal ε i j Z, actual⟩
      by_cases second : k = j
      · subst k
        exact ⟨i, -(oneCollisionNormal ε i j Z), actual.swap⟩
      apply False.elim
      apply discontinuous
      have equal : (fun s => (oneCollisionRealCandidate ε i j Z s k).2) =
          (fun _s : ℝ => (Z k).2) := by
        funext s
        rw [oneCollisionRealCandidate_apply_other ε i j Z k first second s]
        rfl
      rw [equal]
      exact continuousAt_const
    · exact (discontinuous ((continuousAt_pi.mp
        (candidate_continuousAt_of_ne_root ε i j Z atRoot)) k).snd).elim

private theorem candidate_freeFlight
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) (k : Fin N) (t : ℝ)
    (noCollision : ¬ RealTimeOriginalParticleCollisionAt ε
      (oneCollisionRealCandidate ε i j Z) k t) :
    HasDerivAt (fun s => oneCollisionRealCandidate ε i j Z s k)
      ((oneCollisionRealCandidate ε i j Z t k).2, 0) t := by
  by_cases atRoot : t = oneCollisionTime ε i j Z
  · subst t
    have actual := oneCollisionRealCandidate_selectedCollision hZ
    have notFirst : k ≠ i := by
      intro first
      subst k
      exact noCollision ⟨j, oneCollisionNormal ε i j Z, actual⟩
    have notSecond : k ≠ j := by
      intro second
      subst k
      exact noCollision ⟨i, -(oneCollisionNormal ε i j Z), actual.swap⟩
    simpa only [oneCollisionRealCandidate_apply_other ε i j Z k notFirst notSecond] using
      hasDerivAt_configurationFreeTransport_time_apply Z k (oneCollisionTime ε i j Z)
  · exact candidate_hasDerivAt_of_ne_root ε i j Z k atRoot

/-- The actual one-collision chronology domain constructs all literal
original laws on `(0,T)` for the explicit candidate. The domain itself
supplies `ε > 0`, distinct labels, `0 < τ < T`, strict incoming sign and all
other-pair whole-flight exclusions. No global existence premise occurs. -/
theorem originalOnOpenInterval_oneCollisionRealCandidate
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    OriginalHardSphereTrajectoryOnOpenInterval ε
      (oneCollisionRealCandidate ε i j Z) 0 T where
  intervalNonempty := hZ.2.2.1
  remainsNonoverlapping t ht := candidate_nonoverlap hZ ⟨ht.1.le, ht.2.le⟩
  positionContinuous i t _ht := (candidate_position_continuous ε _ _ hZ.2.1 Z i).continuousAt
  velocityLeftContinuous i t _ht := candidate_velocity_leftContinuous ε _ _ Z i t
  contact_is_collision := by
    intro t ht k l ν distinct contact
    exact candidate_contact_is_collision hZ ⟨ht.1.le, ht.2.le⟩ distinct contact
  particleCollision_iff_velocityDiscontinuous i t _ht := candidate_collision_iff_discontinuous hZ i t
  freeFlight i t _ht noCollision := candidate_freeFlight hZ i t noCollision

/-- The constructed candidate starts at the prescribed initial state.
The strictly positive root ensures zero is on the incoming free branch. -/
theorem oneCollisionRealCandidate_initial
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    oneCollisionRealCandidate ε i j Z 0 = Z := by
  rw [oneCollisionRealCandidate_eq_incoming ε i j Z hZ.2.2.2.1.2.2.1.le]
  funext k
  exact freeTransport_zero (Z k)

/-- The constructed endpoint is exactly the existing actual branch map.
Its unique collision is interior, so the terminal time is not moved across
the incoming-value `[0,T)` collision convention. -/
theorem oneCollisionRealCandidate_terminal
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    oneCollisionRealCandidate ε i j Z T = oneCollisionBranch ε T i j Z := by
  rw [oneCollisionRealCandidate_eq_outgoing ε i j Z hZ.2.2.2.1.2.2.2]
  have selected := oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1
  exact (oneCollisionBranch_eq_of_strictContact hZ.1 Z i j hZ.2.1
    (oneCollisionNormal ε i j Z) selected.1.1 selected.2
    hZ.2.2.2.1.2.2.1 hZ.2.2.2.1.2.2.2).symm

end Boltzmann.HardSphere
