module

public import Boltzmann.HardSphere.AlexanderMatchingChronologyDomain
public import Mathlib.Topology.LocallyFinite

/-!
# Fixed-side matching branches and their relative closed sectors

Each Boolean mask chooses an incoming or outgoing affine formula for each
actual matching edge, on the common real physical clock. The mask is
fixed while the initial configuration and observation time vary. These
ambient branches are jointly continuous on the exact pair-root domain;
they are not asserted nonoverlapping or ordinary outside their sectors.

The sectors are closed in the product of the genuine matching-domain
subtype and the closed physical horizon. All masks are retained, so
coincident roots and crossings of distinct disjoint roots are permitted.
At a root both closed sectors contain the point, although their ambient
velocity values need not agree. Their future quotient identification is
a separate genuine collision-boundary gluing theorem, not assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The fixed-mask ambient matching branch. `true` selects the exact
outgoing affine continuation, and `false` selects the incoming free
flight. Both use real time `t`, not a normalized parameter. -/
def matchingFixedSideRealBranch {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) : Boltzmann.Configuration d N := by
  classical
  exact fun k => if hasEdge : ∃ e, M.Contains e k then
      if σ (Classical.choose hasEdge) = true then
        configurationFreeTransport
          (t - oneCollisionTime ε (M.left (Classical.choose hasEdge))
            (M.right (Classical.choose hasEdge)) Z)
          (oneCollisionRealCandidatePostState ε (M.left (Classical.choose hasEdge))
            (M.right (Classical.choose hasEdge)) Z) k
      else configurationFreeTransport t Z k
    else configurationFreeTransport t Z k

/-- A selected label uses its unique edge's prescribed side. The proof
uses endpoint injectivity, independently of the numerical collision roots. -/
theorem matchingFixedSideRealBranch_apply_of_contains {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) (e : Fin m) (k : Fin N)
    (contains : M.Contains e k) :
    matchingFixedSideRealBranch ε M σ Z t k =
      if σ e = true then
        configurationFreeTransport (t - oneCollisionTime ε (M.left e) (M.right e) Z)
          (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) Z) k
      else configurationFreeTransport t Z k := by
  classical
  have hasEdge : ∃ f, M.Contains f k := ⟨e, contains⟩
  have same : Classical.choose hasEdge = e :=
    M.contains_unique (Classical.choose_spec hasEdge) contains
  simp only [matchingFixedSideRealBranch, dite_eq_left hasEdge, same]

/-- Exact first-endpoint formula for every mask and real time. -/
theorem matchingFixedSideRealBranch_apply_left {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) (e : Fin m) :
    matchingFixedSideRealBranch ε M σ Z t (M.left e) =
      if σ e = true then
        configurationFreeTransport (t - oneCollisionTime ε (M.left e) (M.right e) Z)
          (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) Z) (M.left e)
      else configurationFreeTransport t Z (M.left e) :=
  matchingFixedSideRealBranch_apply_of_contains ε M σ Z t e (M.left e) (Or.inl rfl)

/-- Exact second-endpoint formula with the same actual root and clock. -/
theorem matchingFixedSideRealBranch_apply_right {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) (e : Fin m) :
    matchingFixedSideRealBranch ε M σ Z t (M.right e) =
      if σ e = true then
        configurationFreeTransport (t - oneCollisionTime ε (M.left e) (M.right e) Z)
          (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) Z) (M.right e)
      else configurationFreeTransport t Z (M.right e) :=
  matchingFixedSideRealBranch_apply_of_contains ε M σ Z t e (M.right e) (Or.inr rfl)

/-- Unused labels remain literal free flights on every ambient branch. -/
theorem matchingFixedSideRealBranch_apply_unused {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) (k : Fin N)
    (unused : ∀ e, ¬ M.Contains e k) :
    matchingFixedSideRealBranch ε M σ Z t k = configurationFreeTransport t Z k := by
  classical
  have noEdge : ¬ ∃ e, M.Contains e k := not_exists.mpr unused
  simp only [matchingFixedSideRealBranch, dite_eq_right noEdge]

/-- For an empty matching every fixed-mask branch is exactly free
transport. No arbitrary phase is certified as a physical initial state. -/
theorem matchingFixedSideRealBranch_empty {d N : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N 0) (σ : Fin 0 → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) :
    matchingFixedSideRealBranch ε M σ Z t = configurationFreeTransport t Z := by
  funext k
  apply matchingFixedSideRealBranch_apply_unused
  intro e
  exact Fin.elim0 e

private theorem continuousAt_actualOutgoingPairFlight
    {d N : ℕ} {ε T : ℝ} {i j : Fin N}
    (hij : i ≠ j) (p : Boltzmann.Configuration d N × ℝ)
    (pairDomain : p.1 ∈ oneCollisionDomain ε T i j) :
    ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      configurationFreeTransport (q.2 - oneCollisionTime ε i j q.1)
        (oneCollisionRealCandidatePostState ε i j q.1)) p := by
  have root : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionTime ε i j q.1) p :=
    ((contDiffAt_oneCollisionTime ε i j p.1 (ne_of_gt pairDomain.1)
      (ne_of_gt pairDomain.2.1)).continuousAt).comp
        (x := p) (f := fun q : Boltzmann.Configuration d N × ℝ => q.1) continuousAt_fst
  have normal : ContinuousAt (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionNormal ε i j q.1) p :=
    ((contDiffAt_oneCollisionNormal ε i j p.1 (ne_of_gt pairDomain.1)
      (ne_of_gt pairDomain.2.1)).continuousAt).comp
        (x := p) (f := fun q : Boltzmann.Configuration d N × ℝ => q.1) continuousAt_fst
  apply continuousAt_pi.mpr
  intro k
  by_cases first : k = i
  · subst k
    simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_first _ _ _ _ hij]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    fun_prop
  · by_cases second : k = j
    · subst k
      simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
        configurationCollisionUpdate_apply_second]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      fun_prop
    · simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
        configurationCollisionUpdate_apply_other _ _ _ _ _ first second]
      unfold freeTransport
      fun_prop

/-- Every fixed-side ambient branch is jointly continuous on exactly
the all-edge root domain times the real physical clock. This is full
phase continuity of a fixed branch, not continuity of the jumping
incoming-at-root candidate and not a branch nonoverlap assertion. -/
theorem continuousOn_matchingFixedSideRealBranch {d N m : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    ContinuousOn (fun p : Boltzmann.Configuration d N × ℝ =>
      matchingFixedSideRealBranch ε M σ p.1 p.2)
      ({Z | ∀ e, Z ∈ oneCollisionDomain ε T (M.left e) (M.right e)} ×ˢ
        (Set.univ : Set ℝ)) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
        matchingFixedSideRealBranch ε M σ q.1 q.2 k) =
        (fun q => if σ e = true then
          configurationFreeTransport (q.2 - oneCollisionTime ε (M.left e) (M.right e) q.1)
            (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) q.1) k
          else configurationFreeTransport q.2 q.1 k) := by
      funext q
      exact matchingFixedSideRealBranch_apply_of_contains ε M σ q.1 q.2 e k contains
    rw [formula]
    by_cases outgoing : σ e = true
    · simp only [ite_eq_left outgoing]
      exact (continuous_apply k).continuousAt.comp
        (x := p)
        (f := fun q : Boltzmann.Configuration d N × ℝ =>
          configurationFreeTransport (q.2 - oneCollisionTime ε (M.left e) (M.right e) q.1)
            (oneCollisionRealCandidatePostState ε (M.left e) (M.right e) q.1))
        (continuousAt_actualOutgoingPairFlight (M.left_ne_right e) p (hp.1 e))
    · simp only [ite_eq_right outgoing]
      unfold configurationFreeTransport freeTransport
      fun_prop
  · have unused : ∀ e, ¬ M.Contains e k := not_exists.mp hasEdge
    have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
        matchingFixedSideRealBranch ε M σ q.1 q.2 k) =
        (fun q => configurationFreeTransport q.2 q.1 k) := by
      funext q
      exact matchingFixedSideRealBranch_apply_unused ε M σ q.1 q.2 k unused
    rw [formula]
    unfold configurationFreeTransport freeTransport
    fun_prop

/-- The literal product of the genuine geometric domain and the closed
real observation interval. Both are subtypes with their inherited
topologies; the collision quotient is not involved in this carrier. -/
abbrev MatchingChronologyWindow {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) :=
  matchingChronologyDomain (d := d) ε T M × Icc (0 : ℝ) T

/-- Joint ambient branch continuity restricts to the actual window
carrier. This does not supply an ordinary lift of the branch on the
whole window: only its own closed sector can justify that future lift. -/
theorem continuous_matchingFixedSideRealBranch_window {d N m : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    Continuous (fun p : MatchingChronologyWindow (d := d) ε T M =>
      matchingFixedSideRealBranch ε M σ p.1.1 p.2.1) := by
  have inclusion : Continuous
      (fun p : MatchingChronologyWindow (d := d) ε T M => (p.1.1, p.2.1)) := by
    fun_prop
  exact ContinuousOn.comp_continuous
    (g := fun q : Boltzmann.Configuration d N × ℝ =>
      matchingFixedSideRealBranch ε M σ q.1 q.2)
    (f := fun p : MatchingChronologyWindow (d := d) ε T M => (p.1.1, p.2.1))
    (continuousOn_matchingFixedSideRealBranch ε T M σ) inclusion
    (fun p => ⟨p.1.property.2.2.1, Set.mem_univ _⟩)

/-- The relative closed sector for a fixed mask. Equality belongs to
both sides of each real collision hypersurface, retaining every
coincident-root corner. -/
def matchingClosedSector {d N m : ℕ} (ε T : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    Set (MatchingChronologyWindow (d := d) ε T M) :=
  {p | ∀ e, if σ e = true then
    oneCollisionTime ε (M.left e) (M.right e) p.1.1 ≤ p.2.1
    else p.2.1 ≤ oneCollisionTime ε (M.left e) (M.right e) p.1.1}

/-- Membership retains each actual root and its fixed side without an
ordering or distinctness condition on the different roots. -/
theorem mem_matchingClosedSector_iff {d N m : ℕ} {ε T : ℝ}
    {M : CollisionLabelMatching N m} {σ : Fin m → Bool}
    {p : MatchingChronologyWindow (d := d) ε T M} :
    p ∈ matchingClosedSector ε T M σ ↔
      ∀ e, if σ e = true then
        oneCollisionTime ε (M.left e) (M.right e) p.1.1 ≤ p.2.1
        else p.2.1 ≤ oneCollisionTime ε (M.left e) (M.right e) p.1.1 := Iff.rfl

private theorem continuous_matchingWindow_root {d N m : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N m) (e : Fin m) :
    Continuous (fun p : MatchingChronologyWindow (d := d) ε T M =>
      oneCollisionTime ε (M.left e) (M.right e) p.1.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have pairDomain := p.1.property.2.2.1 e
  exact ((contDiffAt_oneCollisionTime ε (M.left e) (M.right e) p.1.1
    (ne_of_gt pairDomain.1) (ne_of_gt pairDomain.2.1)).continuousAt).comp
      (x := p) (f := fun q : MatchingChronologyWindow (d := d) ε T M => q.1.1)
      (by fun_prop)

/-- Each sector is closed in the *actual window subtype product*.
Ambient closedness is not asserted, since the geometric initial-data
domain is open. -/
theorem isClosed_matchingClosedSector {d N m : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    IsClosed (matchingClosedSector (d := d) ε T M σ) := by
  have equal : matchingClosedSector (d := d) ε T M σ =
      ⋂ e, {p : MatchingChronologyWindow (d := d) ε T M |
        if σ e = true then
          oneCollisionTime ε (M.left e) (M.right e) p.1.1 ≤ p.2.1
        else p.2.1 ≤ oneCollisionTime ε (M.left e) (M.right e) p.1.1} := by
    ext p
    simp only [matchingClosedSector, mem_ofPred_eq, mem_iInter]
  rw [equal]
  apply isClosed_iInter
  intro e
  have time : Continuous
      (fun p : MatchingChronologyWindow (d := d) ε T M => p.2.1) := by fun_prop
  by_cases outgoing : σ e = true
  · simp only [ite_eq_left outgoing]
    exact isClosed_le (continuous_matchingWindow_root ε T M e) time
  · simp only [ite_eq_right outgoing]
    exact isClosed_le time (continuous_matchingWindow_root ε T M e)

/-- The finite family of all Boolean sectors covers the whole genuine
window. Choosing the strict outgoing side leaves equality incoming in
this witness, while every other compatible boundary mask stays present. -/
theorem iUnion_matchingClosedSector {d N m : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N m) :
    (⋃ σ : Fin m → Bool, matchingClosedSector (d := d) ε T M σ) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  let σ : Fin m → Bool := fun e =>
    if oneCollisionTime ε (M.left e) (M.right e) p.1.1 < p.2.1 then true else false
  apply mem_iUnion.mpr
  refine ⟨σ, ?_⟩
  intro e
  by_cases after : oneCollisionTime ε (M.left e) (M.right e) p.1.1 < p.2.1
  · simpa [σ, after] using after.le
  · simpa [σ, after] using le_of_not_gt after

/-- This closed-cover family is locally finite solely because its mask
index is finite. No physical event-discreteness premise is introduced. -/
theorem locallyFinite_matchingClosedSector {d N m : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N m) :
    LocallyFinite (matchingClosedSector (d := d) ε T M) :=
  locallyFinite_of_finite _

/-- With no selected edge, every mask's sector is the whole actual
free-window carrier. The carrier still retains all-particle separation. -/
theorem matchingClosedSector_empty {d N : ℕ}
    (ε T : ℝ) (M : CollisionLabelMatching N 0) (σ : Fin 0 → Bool) :
    matchingClosedSector (d := d) ε T M σ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p e
  exact Fin.elim0 e

end Boltzmann.HardSphere
