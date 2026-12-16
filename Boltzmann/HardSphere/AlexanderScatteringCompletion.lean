module

public import Boltzmann.HardSphere.AlexanderScatteringFreeEndcaps
public import Boltzmann.HardSphere.AlexanderOriginalLocalGluing
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalCenteredComparison
public import Boltzmann.HardSphere.BFKRealTimeCollisionBound

/-!
# Actual whole-real completion of a finite history with scattering ends

The displayed path keeps every phase of the given CLOSED finite history
and appends its actual free past and future. Geometry constructs open free
endcaps; genuine local original uniqueness proves overlap equality before
gluing. Every whole-real primitive law is then proved for this SAME path.

An exact ordered-pair event correspondence retains labels, normals and the
incoming values. It derives global unordered nonsimultaneity from the
literal finite history, rather than inserting it in a new certificate.
This construction does not assert that a global regular carrier is open,
invariant or the complement of a closed null exceptional set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

private theorem free_at_zero {d N : ℕ} (Z : Boltzmann.Configuration d N) :
    configurationFreeTransport 0 Z = Z := by
  funext i
  exact freeTransport_zero (Z i)

/-- The literal finite history with its own actual free endpoint shears.
Both joins take the left value; later lemmas identify the free endpoint
values with the given history without changing its incoming convention. -/
def alexanderScatteringCompletion {d N : ℕ}
    (Γ : ℝ → Boltzmann.Configuration d N) (left right : ℝ) :
    ℝ → Boltzmann.Configuration d N :=
  originalRealPathGlue
    (originalRealPathGlue (fun t => configurationFreeTransport (t - left) (Γ left)) Γ left)
    (fun t => configurationFreeTransport (t - right) (Γ right)) right

/-- The completed path retains the ENTIRE closed history, including
both joins and any incoming collision in its interior. -/
theorem alexanderScatteringCompletion_eqOn
    {d N : ℕ} (Γ : ℝ → Boltzmann.Configuration d N) (left right : ℝ) :
    EqOn (alexanderScatteringCompletion Γ left right) Γ (Icc left right) := by
  intro t ht
  change (if t ≤ right then
    (if t ≤ left then configurationFreeTransport (t - left) (Γ left) else Γ t)
    else configurationFreeTransport (t - right) (Γ right)) = Γ t
  rw [ite_eq_left ht.2]
  by_cases before : t ≤ left
  · have same : t = left := le_antisymm before ht.1
    subst t
    simp only [le_refl, ite_true, sub_self, free_at_zero]
  · exact ite_eq_right before

/-- The complete past is the actual un-reversed free shear of the left
endpoint state, including the endpoint itself. -/
theorem alexanderScatteringCompletion_past
    {d N : ℕ} (Γ : ℝ → Boltzmann.Configuration d N) {left right t : ℝ}
    (order : left ≤ right) (before : t ≤ left) :
    alexanderScatteringCompletion Γ left right t =
      configurationFreeTransport (t - left) (Γ left) := by
  simp only [alexanderScatteringCompletion, originalRealPathGlue,
    ite_eq_left (before.trans order), ite_eq_left before]

/-- The complete future is the actual free shear of the right endpoint
state, with equality at the join proved rather than discarded. -/
theorem alexanderScatteringCompletion_future
    {d N : ℕ} (Γ : ℝ → Boltzmann.Configuration d N) {left right t : ℝ}
    (order : left ≤ right) (after : right ≤ t) :
    alexanderScatteringCompletion Γ left right t =
      configurationFreeTransport (t - right) (Γ right) := by
  rcases eq_or_lt_of_le after with rfl | later
  · simpa only [sub_self, free_at_zero] using
      alexanderScatteringCompletion_eqOn Γ left right ⟨order, le_rfl⟩
  · exact ite_eq_right (not_le.mpr later)

/-- Geometric tails at two interior noncollisional endpoints construct
ALL whole-real original laws for the literal displayed completion. Neither
global extension nor overlap compatibility is an additional hypothesis. -/
theorem OriginalHardSphereTrajectoryOnOpenInterval.original_scatteringCompletion
    {d N : ℕ} {ε a b left right : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (positive : 0 < ε) (order : left < right)
    (leftInside : left ∈ Ioo a b) (rightInside : right ∈ Ioo a b)
    (pastTail : reverseConfigurationVelocities (Γ left) ∈
      alexanderNondegenerateFreeTailDomain d N ε)
    (futureTail : Γ right ∈ alexanderNondegenerateFreeTailDomain d N ε) :
    RealTimeOriginalHardSphereTrajectory ε (alexanderScatteringCompletion Γ left right) := by
  obtain ⟨p, pp, past⟩ := alexander_pastTail_original_extensions positive pastTail left
  obtain ⟨f, pf, future⟩ := alexander_futureTail_original_extensions positive futureTail right
  apply realTimeOriginal_of_local_openInterval_realizations
  intro t
  let u := min (t - 1) (left - 1)
  let v := max (t + 1) (right + 1)
  have before : u < left := (min_le_right _ _).trans_lt (by linarith)
  have after : right < v := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have time : t ∈ Ioo u v := by
    constructor
    · exact (min_le_left _ _).trans_lt (by linarith)
    · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have pastOriginal := past u before
  have pastCut : left ∈ Ioo u (left + p) := ⟨before, by linarith⟩
  have pastValue : configurationFreeTransport (left - left) (Γ left) = Γ left := by
    simp only [sub_self, free_at_zero]
  have first := originalOnOpenInterval_glue_of_overlap pastOriginal original
    pastCut leftInside
    (pastOriginal.eqOn_inter_of_eq_at original positive pastCut leftInside pastValue)
  have firstCut : right ∈ Ioo u b := ⟨before.trans order, rightInside.2⟩
  have futureOriginal := future v after
  have futureCut : right ∈ Ioo (right - f) v := ⟨by linarith, after⟩
  have futureValue :
      originalRealPathGlue (fun s => configurationFreeTransport (s - left) (Γ left))
        Γ left right = configurationFreeTransport (right - right) (Γ right) := by
    simp only [originalRealPathGlue, ite_eq_right (not_le.mpr order), sub_self, free_at_zero]
  have completed := originalOnOpenInterval_glue_of_overlap first futureOriginal
    firstCut futureCut
    (first.eqOn_inter_of_eq_at futureOriginal positive firstCut futureCut futureValue)
  exact ⟨u, v, alexanderScatteringCompletion Γ left right, time, completed,
    Filter.EventuallyEq.rfl⟩

/-- Exact physical ordered events of the completion are precisely the
same events of the finite history, strictly between its free endpoints.
This is a germ-level correspondence, not a count comparison. -/
theorem realTimeOriginalCollisionAtPair_scatteringCompletion_iff
    {d N : ℕ} {ε left right t : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (positive : 0 < ε) (order : left ≤ right)
    (pastTail : reverseConfigurationVelocities (Γ left) ∈
      alexanderNondegenerateFreeTailDomain d N ε)
    (futureTail : Γ right ∈ alexanderNondegenerateFreeTailDomain d N ε)
    {i j : Fin N} {ω : Boltzmann.Velocity d} :
    RealTimeOriginalCollisionAtPair ε (alexanderScatteringCompletion Γ left right) t i j ω ↔
      t ∈ Ioo left right ∧ RealTimeOriginalCollisionAtPair ε Γ t i j ω := by
  have germ (inside : t ∈ Ioo left right) :
      alexanderScatteringCompletion Γ left right =ᶠ[𝓝 t] Γ := by
    filter_upwards [isOpen_Ioo.mem_nhds inside] with s hs
    exact alexanderScatteringCompletion_eqOn Γ left right ⟨hs.1.le, hs.2.le⟩
  constructor
  · intro collision
    have inside : t ∈ Ioo left right := by
      constructor
      · by_contra notAfter
        have before : t ≤ left := le_of_not_gt notAfter
        have strict := alexander_strictFree_of_reversedTail pastTail
          (sub_nonpos.mpr before) i j collision.distinct
        have contact := contactAtNormal_dist positive.le collision.contact
        rw [alexanderScatteringCompletion_past Γ order before] at contact
        exact (ne_of_gt strict) contact
      · by_contra notBefore
        have after : right ≤ t := le_of_not_gt notBefore
        have strict := (futureTail i j collision.distinct).2 (t - right) (sub_nonneg.mpr after)
        have contact := contactAtNormal_dist positive.le collision.contact
        rw [alexanderScatteringCompletion_future Γ order after] at contact
        exact (ne_of_gt strict) contact
    exact ⟨inside, collision.congr_of_eventuallyEq (germ inside).symm⟩
  · rintro ⟨inside, collision⟩
    exact collision.congr_of_eventuallyEq (germ inside)

/-- Actual unordered pair uniqueness of the finite interior derives
global nonsimultaneity of the constructed completion. There are no new
events on either infinite tail or at either join. -/
theorem noSimultaneousCollisions_scatteringCompletion
    {d N : ℕ} {ε left right : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (positive : 0 < ε) (order : left ≤ right)
    (pastTail : reverseConfigurationVelocities (Γ left) ∈
      alexanderNondegenerateFreeTailDomain d N ε)
    (futureTail : Γ right ∈ alexanderNondegenerateFreeTailDomain d N ε)
    (unique : ∀ t ∈ Ioo left right,
      ∀ (i j k l : Fin N) (ω ω' : Boltzmann.Velocity d),
        RealTimeOriginalCollisionAtPair ε Γ t i j ω →
        RealTimeOriginalCollisionAtPair ε Γ t k l ω' →
          (i = k ∧ j = l) ∨ (i = l ∧ j = k)) :
    RealTimeNoSimultaneousCollisions ε (alexanderScatteringCompletion Γ left right) := by
  intro t i j k l ω ω' first second
  obtain ⟨inside, firstEvent⟩ :=
    (realTimeOriginalCollisionAtPair_scatteringCompletion_iff positive order pastTail futureTail).mp first
  have secondEvent :=
    (realTimeOriginalCollisionAtPair_scatteringCompletion_iff positive order pastTail futureTail).mp second
  exact unique t inside i j k l ω ω' firstEvent secondEvent.2

end Boltzmann.HardSphere
