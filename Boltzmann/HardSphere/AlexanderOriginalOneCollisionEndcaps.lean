module

public import Boltzmann.HardSphere.AlexanderOriginalOneCollisionLocalInterval
public import Boltzmann.HardSphere.AlexanderOriginalLocalGluing

/-!
# Genuine free endcaps for the constructed one-collision path

The actual chronology domain makes both the initial and terminal states
strictly separated. Finite-pair continuity then supplies small symmetric
closed free-flight windows around those states. Shrinking the two radii
below the actual positive root gaps makes the existing real candidate
equal to those literal free flights on both complete closed endcaps.

The local primitive laws are verified directly for the shifted free path;
no unproved generic time-translation certificate is used. Actual equality
then transports those laws to the candidate at both endpoints. Finally,
the initial endcap, the already proved interior `(0,T)` laws, and the
terminal endcap give laws on an open neighborhood containing `[0,T]`.
This is only the single-collision constructive primitive. It does not
assert global existence, finite-word gluing, or an ordinary-state cover.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- Finite-pair continuity supplies a genuine symmetric compact free
window from a strictly separated configuration. No time sampling or
collision-free trajectory certificate replaces the geometric condition. -/
theorem exists_zeroCollisionRealWindow_of_strictSeparation
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (strict : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1) :
    ∃ r : ℝ, 0 < r ∧ Z ∈ originalZeroCollisionRealWindowDomain d N ε (-r) r := by
  have pair (i j : Fin N) : ∀ᶠ s : ℝ in 𝓝 0,
      i ≠ j → ε < dist (configurationFreeTransport s Z i).1
        (configurationFreeTransport s Z j).1 := by
    by_cases distinct : i ≠ j
    · have continuous : ContinuousAt
          (fun s : ℝ => dist (configurationFreeTransport s Z i).1
            (configurationFreeTransport s Z j).1) 0 := by
        unfold configurationFreeTransport freeTransport
        fun_prop
      have initial : ε < dist (configurationFreeTransport 0 Z i).1
          (configurationFreeTransport 0 Z j).1 := by
        simpa only [configurationFreeTransport, freeTransport_zero] using strict i j distinct
      exact (continuous.eventually_const_lt initial).mono (fun _ hs _ => hs)
    · exact Filter.Eventually.of_forall fun _ h => (distinct h).elim
  have nearby : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j : Fin N, i ≠ j →
      ε < dist (configurationFreeTransport s Z i).1
        (configurationFreeTransport s Z j).1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (pair i)
  obtain ⟨r, positive, ball⟩ := Metric.mem_nhds_iff.mp nearby
  refine ⟨r / 2, half_pos positive, ?_⟩
  intro s hs i j distinct
  apply ball ?_ i j distinct
  apply Metric.mem_ball.mpr
  rw [Real.dist_eq, sub_zero]
  have bounded : |s| ≤ r / 2 := abs_le.mpr hs
  exact bounded.trans_lt (half_lt_self positive)

/-- The literal initial state is strictly separated for every distinct
pair, because zero lies strictly before the actual selected root. -/
theorem oneCollisionChronologyDomain_strictSeparation_initial
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    ∀ k l : Fin N, k ≠ l → ε < dist (Z k).1 (Z l).1 := by
  intro k l distinct
  have strict := oneCollisionChronologyDomain_separated_incoming hZ
    (le_refl 0) hZ.2.2.2.1.2.2.1 k l distinct
  simpa only [configurationFreeTransport, freeTransport_zero] using strict

/-- The literal terminal branch state is strictly separated for every
distinct pair, since the remaining outgoing duration is strictly positive. -/
theorem oneCollisionChronologyDomain_strictSeparation_terminal
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    ∀ k l : Fin N, k ≠ l →
      ε < dist (oneCollisionBranch ε T i j Z k).1 (oneCollisionBranch ε T i j Z l).1 := by
  intro k l distinct
  have strict := oneCollisionChronologyDomain_separated_outgoing hZ
    (sub_pos.mpr hZ.2.2.2.1.2.2.2) (le_refl (T - oneCollisionTime ε i j Z)) k l distinct
  rw [← oneCollisionRealCandidate_terminal hZ,
    oneCollisionRealCandidate_eq_outgoing ε i j Z hZ.2.2.2.1.2.2.2]
  exact strict

/-- At every time beyond the root, the actual candidate is the free
transport of its genuine terminal branch state by elapsed time `s - T`.
The identity includes times on both sides of `T`, not just future times. -/
theorem oneCollisionRealCandidate_eq_terminalFreeTransport
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    {s : ℝ} (after : oneCollisionTime ε i j Z < s) :
    oneCollisionRealCandidate ε i j Z s =
      configurationFreeTransport (s - T) (oneCollisionBranch ε T i j Z) := by
  rw [oneCollisionRealCandidate_eq_outgoing ε i j Z after,
    ← oneCollisionRealCandidate_terminal hZ,
    oneCollisionRealCandidate_eq_outgoing ε i j Z hZ.2.2.2.1.2.2.2]
  funext k
  change freeTransport (s - oneCollisionTime ε i j Z)
      (oneCollisionRealCandidatePostState ε i j Z k) =
    freeTransport (s - T) (freeTransport (T - oneCollisionTime ε i j Z)
      (oneCollisionRealCandidatePostState ε i j Z k))
  rw [← freeTransport_add]
  congr 1
  ring

/-- A genuine neighborhood of zero is on the initial free branch. -/
theorem oneCollisionRealCandidate_eventuallyEq_initialFreeTransport
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    oneCollisionRealCandidate ε i j Z =ᶠ[𝓝 (0 : ℝ)]
      (fun s => configurationFreeTransport s Z) := by
  filter_upwards [Iio_mem_nhds hZ.2.2.2.1.2.2.1] with s hs
  exact oneCollisionRealCandidate_eq_incoming ε i j Z hs.le

/-- A genuine neighborhood of the terminal time is the terminal state's
free flight. This uses the actual positive root-to-terminal gap. -/
theorem oneCollisionRealCandidate_eventuallyEq_terminalFreeTransport
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    oneCollisionRealCandidate ε i j Z =ᶠ[𝓝 T]
      (fun s => configurationFreeTransport (s - T) (oneCollisionBranch ε T i j Z)) := by
  filter_upwards [Ioi_mem_nhds hZ.2.2.2.1.2.2.2] with s hs
  exact oneCollisionRealCandidate_eq_terminalFreeTransport hZ hs

/-- Construct two positive closed free endcaps. The displayed bounds keep
them strictly away from the actual collision. Both compact geometric
domains and both exact candidate identities are provided as conclusions. -/
theorem oneCollisionRealCandidate_freeEndcaps
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
      r₀ < oneCollisionTime ε i j Z ∧ r₁ < T - oneCollisionTime ε i j Z ∧
      Z ∈ originalZeroCollisionRealWindowDomain d N ε (-r₀) r₀ ∧
      oneCollisionBranch ε T i j Z ∈
        originalZeroCollisionRealWindowDomain d N ε (-r₁) r₁ ∧
      Set.EqOn (oneCollisionRealCandidate ε i j Z)
        (fun s => configurationFreeTransport s Z) (Icc (-r₀) r₀) ∧
      Set.EqOn (oneCollisionRealCandidate ε i j Z)
        (fun s => configurationFreeTransport (s - T) (oneCollisionBranch ε T i j Z))
        (Icc (T - r₁) (T + r₁)) := by
  obtain ⟨a, ha, initialFree⟩ := exists_zeroCollisionRealWindow_of_strictSeparation
    (oneCollisionChronologyDomain_strictSeparation_initial hZ)
  obtain ⟨b, hb, terminalFree⟩ := exists_zeroCollisionRealWindow_of_strictSeparation
    (oneCollisionChronologyDomain_strictSeparation_terminal hZ)
  let r₀ := min a (oneCollisionTime ε i j Z / 2)
  let r₁ := min b ((T - oneCollisionTime ε i j Z) / 2)
  have rootPositive : 0 < oneCollisionTime ε i j Z := hZ.2.2.2.1.2.2.1
  have tailPositive : 0 < T - oneCollisionTime ε i j Z :=
    sub_pos.mpr hZ.2.2.2.1.2.2.2
  have p₀ : 0 < r₀ := lt_min ha (half_pos rootPositive)
  have p₁ : 0 < r₁ := lt_min hb (half_pos tailPositive)
  have small₀ : r₀ ≤ a := min_le_left _ _
  have small₁ : r₁ ≤ b := min_le_left _ _
  have gap₀ : r₀ < oneCollisionTime ε i j Z :=
    (min_le_right _ _).trans_lt (half_lt_self rootPositive)
  have gap₁ : r₁ < T - oneCollisionTime ε i j Z :=
    (min_le_right _ _).trans_lt (half_lt_self tailPositive)
  refine ⟨r₀, r₁, p₀, p₁, gap₀, gap₁, ?_, ?_, ?_, ?_⟩
  · intro s hs k l distinct
    apply initialFree s ?_ k l distinct
    constructor
    · linarith only [small₀, hs.1]
    · exact hs.2.trans small₀
  · intro s hs k l distinct
    apply terminalFree s ?_ k l distinct
    constructor
    · linarith only [small₁, hs.1]
    · exact hs.2.trans small₁
  · intro s hs
    exact oneCollisionRealCandidate_eq_incoming ε i j Z (hs.2.trans gap₀.le)
  · intro s hs
    apply oneCollisionRealCandidate_eq_terminalFreeTransport hZ
    linarith only [gap₁, hs.1]

private theorem shiftedFree_originalOnOpenInterval
    {d N : ℕ} {ε r : ℝ} {W : Boltzmann.Configuration d N}
    (hε : 0 < ε) (positive : 0 < r)
    (separated : W ∈ originalZeroCollisionRealWindowDomain d N ε (-r) r)
    (center : ℝ) :
    OriginalHardSphereTrajectoryOnOpenInterval ε
      (fun s => configurationFreeTransport (s - center) W) (center - r) (center + r) where
  intervalNonempty := by linarith
  remainsNonoverlapping := by
    intro s hs k l distinct
    apply (separated (s - center) ?_ k l distinct).le
    constructor <;> linarith only [hs.1, hs.2]
  positionContinuous := by
    intro k s _hs
    unfold configurationFreeTransport freeTransport
    fun_prop
  velocityLeftContinuous := by
    intro k s _hs
    change ContinuousWithinAt (fun _t : ℝ => (W k).2) (Iic s) s
    exact continuousWithinAt_const
  contact_is_collision := by
    intro s hs k l ν distinct contact
    have strict := separated (s - center)
      (show s - center ∈ Icc (-r) r by constructor <;> linarith only [hs.1, hs.2])
      k l distinct
    exact ((ne_of_gt strict) (contactAtNormal_dist hε.le contact)).elim
  particleCollision_iff_velocityDiscontinuous := by
    intro k s _hs
    constructor
    · rintro ⟨l, ν, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      apply False.elim
      apply discontinuous
      change ContinuousAt (fun _t : ℝ => (W k).2) s
      exact continuousAt_const
  freeFlight := by
    intro k s _hs _noCollision
    have elapsed : HasDerivAt (fun t : ℝ => t - center) 1 s :=
      (hasDerivAt_id s).sub_const center
    have derivative := (hasDerivAt_configurationFreeTransport_time_apply W k (s - center)).scomp
      s elapsed
    simpa only [one_smul, Function.comp_def] using derivative

/-- Actual local source laws hold on both endpoint neighborhoods, not
only on the previously established interior `(0,T)`. Their proof uses the
constructed compact free windows and literal equalities above. -/
theorem oneCollisionRealCandidate_original_endcaps
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε
        (oneCollisionRealCandidate ε i j Z) (-r₀) r₀ ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε
        (oneCollisionRealCandidate ε i j Z) (T - r₁) (T + r₁) := by
  obtain ⟨r₀, r₁, p₀, p₁, _gap₀, _gap₁, initialFree, terminalFree, initialEq, terminalEq⟩ :=
    oneCollisionRealCandidate_freeEndcaps hZ
  refine ⟨r₀, r₁, p₀, p₁, ?_, ?_⟩
  · have free := originalOnOpenInterval_configurationFreeTransport_of_realWindow hZ.1
      (show -r₀ < r₀ by linarith) initialFree
    exact free.congr (fun _ hs => initialEq ⟨hs.1.le, hs.2.le⟩)
  · have free := shiftedFree_originalOnOpenInterval hZ.1 p₁ terminalFree T
    exact free.congr (fun _ hs => terminalEq ⟨hs.1.le, hs.2.le⟩)

/-- The literal one-collision candidate satisfies every local original
law on an open real interval containing the entire closed horizon `[0,T]`.
This conclusion is obtained only after constructing both genuine free
endcaps. No global extension or arbitrary finite-word realization is claimed. -/
theorem oneCollisionRealCandidate_original_neighborhood_closedHorizon
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    ∃ a b : ℝ, a < 0 ∧ T < b ∧ Icc (0 : ℝ) T ⊆ Ioo a b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε (oneCollisionRealCandidate ε i j Z) a b := by
  obtain ⟨r₀, r₁, p₀, p₁, initial, terminal⟩ :=
    oneCollisionRealCandidate_original_endcaps hZ
  have interior := originalOnOpenInterval_oneCollisionRealCandidate hZ
  have hab : -r₀ < T + r₁ := by linarith only [p₀, p₁, hZ.2.2.1]
  refine ⟨-r₀, T + r₁, neg_neg_of_pos p₀, lt_add_of_pos_right T p₁, ?_, ?_⟩
  · intro s hs
    constructor <;> linarith only [p₀, p₁, hs.1, hs.2]
  · apply originalOnOpenInterval_of_local_realizations hab
    intro s hs
    by_cases positive : 0 < s
    · by_cases before : s < T
      · exact ⟨0, T, oneCollisionRealCandidate ε i j Z, ⟨positive, before⟩,
          interior, Filter.EventuallyEq.rfl⟩
      · refine ⟨T - r₁, T + r₁, oneCollisionRealCandidate ε i j Z,
          ⟨?_, hs.2⟩, terminal, Filter.EventuallyEq.rfl⟩
        have after : T ≤ s := le_of_not_gt before
        linarith only [p₁, after]
    · refine ⟨-r₀, r₀, oneCollisionRealCandidate ε i j Z,
        ⟨hs.1, ?_⟩, initial, Filter.EventuallyEq.rfl⟩
      have nonpositive : s ≤ 0 := le_of_not_gt positive
      exact nonpositive.trans_lt p₀

end Boltzmann.HardSphere
