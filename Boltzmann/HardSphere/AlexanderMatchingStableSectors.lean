module

public import Boltzmann.HardSphere.AlexanderMatchingSectors
public import Boltzmann.HardSphere.AlexanderMatchingRawSmooth

/-!
# Actual side masks and their local stability away from roots

The actual incoming-at-root candidate has an exact fixed-side formula
at every point: a mask entry is outgoing precisely when its selected
root is strictly before the common physical observation time. At a root
the mask is incoming. This algebraic identity assumes no admissibility.

At a point off every selected root, continuity of the genuine root
functions makes this finite mask locally constant in both the initial
configuration and the real observation time. The nonzero speed and
discriminant conditions are the exact analytic root hypotheses; they do
not assert nonoverlap or a physical realization outside the actual
geometric domains. Distinct internal roots may still coincide.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- The literal strict outgoing mask at a common physical time. Equality
with an actual root selects the incoming side. -/
def matchingRootSideMask {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (Z : Boltzmann.Configuration d N) (t : ℝ) :
    Fin m → Bool := fun e => decide (oneCollisionTime ε (M.left e) (M.right e) Z < t)

/-- The actual matching candidate equals its own strict root-side mask
branch at every configuration and time, with no endpoint discarded. -/
theorem matchingRealCandidate_eq_fixedSideRootMask
    {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (Z : Boltzmann.Configuration d N) (t : ℝ) :
    matchingRealCandidate ε M Z t =
      matchingFixedSideRealBranch ε M (matchingRootSideMask ε M Z t) Z t := by
  funext k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    rw [matchingRealCandidate_apply_of_contains ε M Z t e k contains,
      matchingFixedSideRealBranch_apply_of_contains ε M
        (matchingRootSideMask ε M Z t) Z t e k contains]
    by_cases after : oneCollisionTime ε (M.left e) (M.right e) Z < t
    · rw [oneCollisionRealCandidate_eq_outgoing ε (M.left e) (M.right e) Z after]
      simp only [matchingRootSideMask, after, decide_true, ite_true]
    · rw [oneCollisionRealCandidate_eq_incoming ε (M.left e) (M.right e) Z
        (le_of_not_gt after)]
      simp only [matchingRootSideMask, after, decide_false, Bool.false_eq_true, ite_false]
  · rw [matchingRealCandidate_apply_unused ε M Z t k (not_exists.mp hasEdge),
      matchingFixedSideRealBranch_apply_unused ε M
        (matchingRootSideMask ε M Z t) Z t k (not_exists.mp hasEdge)]

/-- The actual finite side mask is locally constant jointly in initial
phase and time away from every selected root. No ordering or distinctness
between the selected roots is needed. -/
theorem matchingRootSideMask_eventuallyEq_of_ne_roots
    {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (p : Boltzmann.Configuration d N × ℝ)
    (speed : ∀ e, ‖oneCollisionRelativeVelocity (M.left e) (M.right e) p.1‖ ^ 2 ≠ 0)
    (discriminant : ∀ e, affineCollisionDiscriminant ε
      (oneCollisionRelativePosition (M.left e) (M.right e) p.1)
      (oneCollisionRelativeVelocity (M.left e) (M.right e) p.1) ≠ 0)
    (offRoot : ∀ e, p.2 ≠ oneCollisionTime ε (M.left e) (M.right e) p.1) :
    (fun q : Boltzmann.Configuration d N × ℝ => matchingRootSideMask ε M q.1 q.2)
      =ᶠ[𝓝 p] (fun _ => matchingRootSideMask ε M p.1 p.2) := by
  have signs : ∀ e, ∀ᶠ q : Boltzmann.Configuration d N × ℝ in 𝓝 p,
      (oneCollisionTime ε (M.left e) (M.right e) q.1 < q.2 ↔
        oneCollisionTime ε (M.left e) (M.right e) p.1 < p.2) := by
    intro e
    have root : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
        oneCollisionTime ε (M.left e) (M.right e) q.1) p :=
      (contDiffAt_oneCollisionTime ε (M.left e) (M.right e) p.1
        (speed e) (discriminant e)).continuousAt.comp
          (x := p) (f := fun q : Boltzmann.Configuration d N × ℝ => q.1) continuousAt_fst
    by_cases after : oneCollisionTime ε (M.left e) (M.right e) p.1 < p.2
    · filter_upwards [root.eventually_lt continuousAt_snd after] with q nearby
      exact iff_of_true nearby after
    · have before : p.2 < oneCollisionTime ε (M.left e) (M.right e) p.1 :=
        lt_of_le_of_ne (le_of_not_gt after) (offRoot e)
      filter_upwards [continuousAt_snd.eventually_lt root before] with q nearby
      exact iff_of_false (not_lt_of_ge nearby.le) after
  filter_upwards [Filter.eventually_all.mpr signs] with q hq
  funext e
  exact decide_eq_decide.mpr (hq e)

/-- Near a point off all selected roots, the genuine matching candidate
is the one fixed ambient side branch chosen at the base point. This is
joint eventual equality, not continuity of its jumping phase at a root. -/
theorem matchingRealCandidate_eventuallyEq_fixedSide_of_ne_roots
    {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (p : Boltzmann.Configuration d N × ℝ)
    (speed : ∀ e, ‖oneCollisionRelativeVelocity (M.left e) (M.right e) p.1‖ ^ 2 ≠ 0)
    (discriminant : ∀ e, affineCollisionDiscriminant ε
      (oneCollisionRelativePosition (M.left e) (M.right e) p.1)
      (oneCollisionRelativeVelocity (M.left e) (M.right e) p.1) ≠ 0)
    (offRoot : ∀ e, p.2 ≠ oneCollisionTime ε (M.left e) (M.right e) p.1) :
    (fun q : Boltzmann.Configuration d N × ℝ => matchingRealCandidate ε M q.1 q.2)
      =ᶠ[𝓝 p] (fun q => matchingFixedSideRealBranch ε M
        (matchingRootSideMask ε M p.1 p.2) q.1 q.2) := by
  filter_upwards [matchingRootSideMask_eventuallyEq_of_ne_roots ε M p speed discriminant offRoot]
    with q sameMask
  rw [matchingRealCandidate_eq_fixedSideRootMask, sameMask]

/-- The literal incoming-at-root matching candidate is jointly smooth
in phase and physical time at points away from all its selected roots,
on the exact nondegenerate analytic root region. No continuity across a
collision phase jump, nor physical admissibility of ambient neighbors,
is asserted. Actual chronology domains supply these raw hypotheses. -/
theorem contDiffAt_matchingRealCandidate_of_ne_roots
    {d N m : ℕ} (ε : ℝ) (M : CollisionLabelMatching N m)
    (p : Boltzmann.Configuration d N × ℝ)
    (speed : ∀ e, ‖oneCollisionRelativeVelocity (M.left e) (M.right e) p.1‖ ^ 2 ≠ 0)
    (discriminant : ∀ e, affineCollisionDiscriminant ε
      (oneCollisionRelativePosition (M.left e) (M.right e) p.1)
      (oneCollisionRelativeVelocity (M.left e) (M.right e) p.1) ≠ 0)
    (offRoot : ∀ e, p.2 ≠ oneCollisionTime ε (M.left e) (M.right e) p.1) :
    ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      matchingRealCandidate ε M q.1 q.2) p := by
  have raw : p.1 ∈ matchingRawBranchDomain ε M (matchingRootSideMask ε M p.1 p.2) :=
    fun e _reflected => ⟨speed e, discriminant e⟩
  exact (contDiffAt_matchingFixedSideRealBranch ε M
    (matchingRootSideMask ε M p.1 p.2) p raw).congr_of_eventuallyEq
      (matchingRealCandidate_eventuallyEq_fixedSide_of_ne_roots ε M p speed discriminant offRoot)

end Boltzmann.HardSphere
