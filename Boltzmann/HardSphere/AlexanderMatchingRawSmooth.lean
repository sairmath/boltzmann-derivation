module

public import Boltzmann.HardSphere.AlexanderMatchingSectors
public import Boltzmann.HardSphere.AlexanderOneCollisionRawSmooth

/-!
# Raw smooth fixed-mask matching formulas

The ambient matching branch is smooth jointly in the true initial
configuration and real observation time when the actual speed square and
discriminant are nonzero on each edge whose fixed mask selects reflection.
Edges whose mask selects free transport impose no raw root condition.

The backward formula is assembled on the same actual endpoint embedding:
a selected reflected coordinate uses the existing time-reversal inverse,
and all remaining coordinates use free transport by the negative time.
Its raw hypotheses are evaluated at the actual velocity-reversed input.
This is an analytic formula, not an assertion that it reconstructs a
physical trajectory or is an inverse outside separately proved domains.

No sign or order of roots, distinctness of different edge roots, horizon,
nonoverlap, physical realization, or quotient equality is assumed here.
In particular, nondegenerate zero-root values remain in the analytic
regions. Empty matchings and all-free masks remain unconstrained free
transport on the entire finite Euclidean configuration space.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped Topology InnerProductSpace

/-- Only edges whose fixed side is outgoing need the actual nonzero raw
root data. This ambient analytic carrier is not a chronology domain. -/
def matchingRawBranchDomain {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    Set (Boltzmann.Configuration d N) :=
  {Z | ∀ e, σ e = true → Z ∈ oneCollisionRawDomain ε (M.left e) (M.right e)}

/-- The exact mask-dependent raw region is open, including when the
mask is all free or the matching has no edges. -/
theorem isOpen_matchingRawBranchDomain {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    IsOpen (matchingRawBranchDomain (d := d) ε M σ) := by
  have equal : matchingRawBranchDomain (d := d) ε M σ =
      ⋂ e, {Z : Boltzmann.Configuration d N |
        σ e = true → Z ∈ oneCollisionRawDomain ε (M.left e) (M.right e)} := by
    ext Z
    simp only [matchingRawBranchDomain, mem_ofPred_eq, mem_iInter]
  rw [equal]
  apply isOpen_iInter_of_finite
  intro e
  by_cases reflected : σ e = true
  · simpa only [reflected, true_implies, Set.ofPred_mem_eq] using
      isOpen_oneCollisionRawDomain (d := d) ε (M.left e) (M.right e)
  · simpa only [reflected, Bool.false_eq_true, false_implies, ofPred_true] using
      (isOpen_univ : IsOpen (Set.univ : Set (Boltzmann.Configuration d N)))

private theorem contDiffAt_actualOutgoingPairFlight_raw
    {d N : ℕ} (ε : ℝ) (i j : Fin N) (hij : i ≠ j)
    (p : Boltzmann.Configuration d N × ℝ)
    (raw : p.1 ∈ oneCollisionRawDomain ε i j) :
    ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      configurationFreeTransport (q.2 - oneCollisionTime ε i j q.1)
        (oneCollisionRealCandidatePostState ε i j q.1)) p := by
  have firstProjection : ContDiffAt ℝ ⊤
      (fun q : Boltzmann.Configuration d N × ℝ => q.1) p := by fun_prop
  have root : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionTime ε i j q.1) p :=
    (contDiffAt_oneCollisionTime ε i j p.1 raw.1 raw.2).comp p firstProjection
  have normal : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionNormal ε i j q.1) p :=
    (contDiffAt_oneCollisionNormal ε i j p.1 raw.1 raw.2).comp p firstProjection
  have relativeVelocity : ContDiffAt ℝ ⊤
      (fun q : Boltzmann.Configuration d N × ℝ => (q.1 i).2 - (q.1 j).2) p := by
    fun_prop
  have coefficient : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      ⟪(q.1 i).2 - (q.1 j).2, oneCollisionNormal ε i j q.1⟫_ℝ) p :=
    relativeVelocity.inner ℝ normal
  apply contDiffAt_pi.mpr
  intro k
  by_cases first : k = i
  · subst k
    simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
      configurationCollisionUpdate_apply_first _ _ _ _ hij]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    dsimp only
    fun_prop
  · by_cases second : k = j
    · subst k
      simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
        configurationCollisionUpdate_apply_second]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      dsimp only
      fun_prop
    · simp only [configurationFreeTransport, oneCollisionRealCandidatePostState,
        configurationCollisionUpdate_apply_other _ _ _ _ _ first second]
      unfold freeTransport
      fun_prop

/-- Joint smoothness of the genuine fixed-side ambient formula at every
point of its exact mask-dependent raw domain. The real clock is a genuine
variable, not a synthetic parameter replacing physical time. -/
theorem contDiffAt_matchingFixedSideRealBranch {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : Boltzmann.Configuration d N × ℝ)
    (raw : p.1 ∈ matchingRawBranchDomain ε M σ) :
    ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      matchingFixedSideRealBranch ε M σ q.1 q.2) p := by
  apply contDiffAt_pi.mpr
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
    by_cases reflected : σ e = true
    · simp only [ite_eq_left reflected]
      exact contDiffAt_pi.mp (contDiffAt_actualOutgoingPairFlight_raw ε
        (M.left e) (M.right e) (M.left_ne_right e) p (raw e reflected)) k
    · simp only [ite_eq_right reflected]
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

/-- Joint smoothness on the literal raw initial-state carrier times all
real observation times. No root-time inequality is part of this result. -/
theorem contDiffOn_matchingFixedSideRealBranch_rawDomain {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    ContDiffOn ℝ ⊤ (fun p : Boltzmann.Configuration d N × ℝ =>
      matchingFixedSideRealBranch ε M σ p.1 p.2)
      (matchingRawBranchDomain ε M σ ×ˢ (Set.univ : Set ℝ)) := by
  intro p hp
  exact (contDiffAt_matchingFixedSideRealBranch ε M σ p hp.1).contDiffWithinAt

private theorem contDiffAt_oneCollisionBranch_joint_raw
    {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (p : Boltzmann.Configuration d N × ℝ)
    (raw : p.1 ∈ oneCollisionRawDomain ε i j) :
    ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionBranch ε q.2 i j q.1) p := by
  have firstProjection : ContDiffAt ℝ ⊤
      (fun q : Boltzmann.Configuration d N × ℝ => q.1) p := by fun_prop
  have root : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionTime ε i j q.1) p :=
    (contDiffAt_oneCollisionTime ε i j p.1 raw.1 raw.2).comp p firstProjection
  have normal : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionNormal ε i j q.1) p :=
    (contDiffAt_oneCollisionNormal ε i j p.1 raw.1 raw.2).comp p firstProjection
  have relativeVelocity : ContDiffAt ℝ ⊤
      (fun q : Boltzmann.Configuration d N × ℝ => (q.1 i).2 - (q.1 j).2) p := by
    fun_prop
  have coefficient : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      ⟪(q.1 i).2 - (q.1 j).2, oneCollisionNormal ε i j q.1⟫_ℝ) p :=
    relativeVelocity.inner ℝ normal
  apply contDiffAt_pi.mpr
  intro k
  by_cases first : k = i
  · simp only [oneCollisionBranch, ite_eq_left first]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    dsimp only
    fun_prop
  · by_cases second : k = j
    · simp only [oneCollisionBranch, ite_eq_right first, ite_eq_left second]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      dsimp only
      fun_prop
    · simp only [oneCollisionBranch, ite_eq_right first, ite_eq_right second]
      unfold freeTransport
      fun_prop

private theorem contDiffAt_oneCollisionInverse_joint_raw
    {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (p : Boltzmann.Configuration d N × ℝ)
    (raw : reverseConfigurationVelocities p.1 ∈ oneCollisionRawDomain ε i j) :
    ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionInverse ε q.2 i j q.1) p := by
  have reversal := contDiff_reverseConfigurationVelocities d N
  have reversedInput : ContDiffAt ℝ ⊤
      (fun q : Boltzmann.Configuration d N × ℝ =>
        (reverseConfigurationVelocities q.1, q.2)) p := by
    have firstProjection : ContDiffAt ℝ ⊤
        (fun q : Boltzmann.Configuration d N × ℝ => q.1) p := by fun_prop
    have secondProjection : ContDiffAt ℝ ⊤
        (fun q : Boltzmann.Configuration d N × ℝ => q.2) p := by fun_prop
    exact (reversal.contDiffAt.comp p firstProjection).prodMk secondProjection
  have branch : ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      oneCollisionBranch ε q.2 i j (reverseConfigurationVelocities q.1)) p :=
    (contDiffAt_oneCollisionBranch_joint_raw ε i j
      (reverseConfigurationVelocities p.1, p.2) raw).comp
        (f := fun q : Boltzmann.Configuration d N × ℝ =>
          (reverseConfigurationVelocities q.1, q.2))
        (g := fun q : Boltzmann.Configuration d N × ℝ =>
          oneCollisionBranch ε q.2 i j q.1) p reversedInput
  exact reversal.contDiffAt.comp p branch

/-- Fixed-mask backward coordinate formula on the actual matching
endpoint embedding. Reflected labels use the already defined pair
inverse; every other label is transported freely by `-t` exactly once. -/
def matchingFixedBackwardBranch {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) : Boltzmann.Configuration d N := by
  classical
  exact fun k => if hasEdge : ∃ e, M.Contains e k then
      if σ (Classical.choose hasEdge) = true then
        oneCollisionInverse ε t (M.left (Classical.choose hasEdge))
          (M.right (Classical.choose hasEdge)) Z k
      else configurationFreeTransport (-t) Z k
    else configurationFreeTransport (-t) Z k

/-- Selected coordinates use their unique genuine edge. This identity
does not assert a whole-configuration pair inverse for a matching. -/
theorem matchingFixedBackwardBranch_apply_of_contains {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) (e : Fin m) (k : Fin N)
    (contains : M.Contains e k) :
    matchingFixedBackwardBranch ε M σ Z t k =
      if σ e = true then oneCollisionInverse ε t (M.left e) (M.right e) Z k
      else configurationFreeTransport (-t) Z k := by
  classical
  have hasEdge : ∃ f, M.Contains f k := ⟨e, contains⟩
  have same : Classical.choose hasEdge = e :=
    M.contains_unique (Classical.choose_spec hasEdge) contains
  simp only [matchingFixedBackwardBranch, dite_eq_left hasEdge, same]

/-- Unused labels in the backward formula are exactly free transports,
independently of all other edges and their computed root times. -/
theorem matchingFixedBackwardBranch_apply_unused {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) (k : Fin N)
    (unused : ∀ e, ¬ M.Contains e k) :
    matchingFixedBackwardBranch ε M σ Z t k = configurationFreeTransport (-t) Z k := by
  classical
  have noEdge : ¬ ∃ e, M.Contains e k := not_exists.mpr unused
  simp only [matchingFixedBackwardBranch, dite_eq_right noEdge]

/-- An empty matching has the literal everywhere-defined free backward
formula, with no physical-state certification inserted. -/
theorem matchingFixedBackwardBranch_empty {d N : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N 0) (σ : Fin 0 → Bool)
    (Z : Boltzmann.Configuration d N) (t : ℝ) :
    matchingFixedBackwardBranch ε M σ Z t = configurationFreeTransport (-t) Z := by
  funext k
  apply matchingFixedBackwardBranch_apply_unused
  intro e
  exact Fin.elim0 e

/-- Joint smoothness of the backward coordinate formula where every
reflected edge has nonzero raw speed square and discriminant at the
actual reversed input. No inverse identity is presumed. -/
theorem contDiffAt_matchingFixedBackwardBranch {d N m : ℕ} (ε : ℝ)
    (M : CollisionLabelMatching N m) (σ : Fin m → Bool)
    (p : Boltzmann.Configuration d N × ℝ)
    (raw : reverseConfigurationVelocities p.1 ∈ matchingRawBranchDomain ε M σ) :
    ContDiffAt ℝ ⊤ (fun q : Boltzmann.Configuration d N × ℝ =>
      matchingFixedBackwardBranch ε M σ q.1 q.2) p := by
  apply contDiffAt_pi.mpr
  intro k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
        matchingFixedBackwardBranch ε M σ q.1 q.2 k) =
        (fun q => if σ e = true then
          oneCollisionInverse ε q.2 (M.left e) (M.right e) q.1 k
          else configurationFreeTransport (-q.2) q.1 k) := by
      funext q
      exact matchingFixedBackwardBranch_apply_of_contains ε M σ q.1 q.2 e k contains
    rw [formula]
    by_cases reflected : σ e = true
    · simp only [ite_eq_left reflected]
      exact contDiffAt_pi.mp (contDiffAt_oneCollisionInverse_joint_raw ε
        (M.left e) (M.right e) p (raw e reflected)) k
    · simp only [ite_eq_right reflected]
      unfold configurationFreeTransport freeTransport
      fun_prop
  · have unused : ∀ e, ¬ M.Contains e k := not_exists.mp hasEdge
    have formula : (fun q : Boltzmann.Configuration d N × ℝ =>
        matchingFixedBackwardBranch ε M σ q.1 q.2 k) =
        (fun q => configurationFreeTransport (-q.2) q.1 k) := by
      funext q
      exact matchingFixedBackwardBranch_apply_unused ε M σ q.1 q.2 k unused
    rw [formula]
    unfold configurationFreeTransport freeTransport
    fun_prop

/-- Smoothness of the actual backward formula on its exact reversed
raw carrier times all real observation times. -/
theorem contDiffOn_matchingFixedBackwardBranch_rawDomain {d N m : ℕ}
    (ε : ℝ) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    ContDiffOn ℝ ⊤ (fun p : Boltzmann.Configuration d N × ℝ =>
      matchingFixedBackwardBranch ε M σ p.1 p.2)
      ((reverseConfigurationVelocities ⁻¹' matchingRawBranchDomain ε M σ) ×ˢ
        (Set.univ : Set ℝ)) := by
  intro p hp
  exact (contDiffAt_matchingFixedBackwardBranch ε M σ p hp.1).contDiffWithinAt

end Boltzmann.HardSphere
