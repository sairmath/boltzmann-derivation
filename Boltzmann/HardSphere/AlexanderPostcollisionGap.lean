module

public import Boltzmann.HardSphere.AlexanderLinearBadSet
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# A genuine contact-free interval after an ordinary collision

A nonstationary affine relative path has only finitely many contact times.
For a finite particle system this isolates time zero whenever every contact
at zero has nonzero relative velocity.  The actual elastic update at a
unique, nongrazing unordered pair satisfies precisely this condition.
Thus a rational checkpoint strictly after the event can be chosen inside
a contact-free interval, as required in Alexander's countable-word argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Polynomial
open scoped InnerProductSpace Topology

/-- Nonzero relative velocity alone makes the complete real contact-time
carrier finite, even if the initial relative position is on the sphere. -/
theorem finite_affineContactTimes_of_velocity_ne_zero
    {d : ℕ} (epsilon : ℝ) (r u : Boltzmann.Position d) (hu : u ≠ 0) :
    {t : ℝ | ‖r + t • u‖ = epsilon}.Finite := by
  let p : ℝ[X] := C (‖u‖ ^ 2) * X ^ 2 + C (2 * inner ℝ r u) * X +
    C (‖r‖ ^ 2 - epsilon ^ 2)
  have heval (t : ℝ) : p.eval t = ‖r + t • u‖ ^ 2 - epsilon ^ 2 := by
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hp : p ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] => p.coeff 2) h
    simp only [p, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      coeff_zero, reduceIte] at hc
    rw [ite_eq_right (by omega : (2 : ℕ) ≠ 1), ite_eq_right (by omega : (2 : ℕ) ≠ 0),
      add_zero, add_zero] at hc
    exact hu (norm_eq_zero.mp (sq_eq_zero_iff.mp hc))
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  change p.eval t = 0
  rw [heval, ht, sub_self]

/-- A finite system has a genuine positive right gap with no pair contact
if each pair already in contact has nonzero relative velocity.  Overlaps
are allowed, and the result excludes all contacts, not just enabled ones. -/
theorem exists_linearContactFree_right_gap
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N)
    (nonstationary : ∀ i j : Fin N, i ≠ j → dist (Z i).1 (Z j).1 = epsilon →
      (Z i).2 - (Z j).2 ≠ 0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s : ℝ, 0 < s → s < delta →
      ∀ i j : Fin N, ¬ LinearContactAt epsilon (Z i) (Z j) s := by
  have hpair (i j : Fin N) : {s : ℝ | LinearContactAt epsilon (Z i) (Z j) s}.Finite := by
    by_cases hcontact : dist (Z i).1 (Z j).1 = epsilon
    · have hij : i ≠ j := by
        intro h
        subst j
        exact hepsilon.ne' (by simpa using hcontact.symm)
      have hn := nonstationary i j hij hcontact
      have heq (s : ℝ) :
          ((Z i).1 + s • (Z i).2) - ((Z j).1 + s • (Z j).2) =
            ((Z i).1 - (Z j).1) + s • ((Z i).2 - (Z j).2) := by module
      simpa only [LinearContactAt, Boltzmann.Kinetic.freeTransport, dist_eq_norm, heq] using
        finite_affineContactTimes_of_velocity_ne_zero epsilon _ _ hn
    · exact finite_linearContactTimes_of_not_initialContact hepsilon _ _ hcontact
  let positiveTimes : Set ℝ := {s | 0 < s ∧ ∃ i j : Fin N, LinearContactAt epsilon (Z i) (Z j) s}
  have hf : positiveTimes.Finite := by
    apply (Set.finite_iUnion fun i => Set.finite_iUnion fun j => hpair i j).subset
    rintro s ⟨_, i, j, hs⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hs⟩⟩
  have hn : positiveTimesᶜ ∈ 𝓝 (0 : ℝ) :=
    hf.isClosed.isOpen_compl.mem_nhds (by simp [positiveTimes])
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨delta, hdelta, ?_⟩
  intro s hs hsd i j hc
  have hb : s ∈ Metric.ball 0 delta := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs] using hsd
  exact hball hb ⟨hs, i, j, hc⟩

/-- The actual two-particle elastic update at a unique unordered contact
has a contact-free positive right interval.  The incoming strict sign,
unit oriented normal and original carrier uniqueness remain explicit. -/
theorem exists_postCollision_contactFree_right_gap
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (omega : Boltzmann.Velocity d) (homega : ‖omega‖ = 1)
    (incoming : collisionCoefficient (Z i).2 (Z j).2 omega < 0)
    (uniquePair : ∀ k l : Fin N, k ≠ l → dist (Z k).1 (Z l).1 = epsilon →
      (k = i ∧ l = j) ∨ (k = j ∧ l = i)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s : ℝ, 0 < s → s < delta →
      ∀ k l : Fin N, ¬ LinearContactAt epsilon
        (configurationCollisionUpdate Z i j omega k)
        (configurationCollisionUpdate Z i j omega l) s := by
  apply exists_linearContactFree_right_gap hepsilon
  intro k l hkl hc
  have hp (a : Fin N) : (configurationCollisionUpdate Z i j omega a).1 = (Z a).1 :=
    position_configurationCollisionUpdate Z i j a omega hij
  rw [hp, hp] at hc
  have hv : (configurationCollisionUpdate Z i j omega i).2 -
      (configurationCollisionUpdate Z i j omega j).2 ≠ 0 := by
    rw [configurationCollisionUpdate_apply_first Z i j omega hij,
      configurationCollisionUpdate_apply_second]
    change postVelocity (Z i).2 (Z j).2 omega -
      postPartnerVelocity (Z i).2 (Z j).2 omega ≠ 0
    intro heq
    have hcoef := collisionCoefficient_post (Z i).2 (Z j).2 omega homega
    unfold collisionCoefficient at hcoef
    rw [heq, inner_zero_left] at hcoef
    change collisionCoefficient (Z i).2 (Z j).2 omega < 0 at incoming
    unfold collisionCoefficient at incoming
    linarith
  rcases uniquePair k l hkl hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv
  · exact fun h => hv (by simpa only [sub_eq_zero] using (sub_eq_zero.mp h).symm)

/-- A positive contact-free gap contains an absolute rational checkpoint,
even though the collision time itself is an arbitrary real number. -/
theorem exists_rational_postCollision_checkpoint
    {d N : ℕ} (epsilon eventTime : ℝ) (Z : Boltzmann.Configuration d N)
    (gap : ∃ delta : ℝ, 0 < delta ∧ ∀ s : ℝ, 0 < s → s < delta →
      ∀ i j : Fin N, ¬ LinearContactAt epsilon (Z i) (Z j) s) :
    ∃ q : ℚ, eventTime < q ∧ ∀ s : ℝ, 0 < s → s ≤ (q : ℝ) - eventTime →
      ∀ i j : Fin N, ¬ LinearContactAt epsilon (Z i) (Z j) s := by
  obtain ⟨delta, hd, hgap⟩ := gap
  obtain ⟨q, htq, hqt⟩ := exists_rat_btwn (show eventTime < eventTime + delta by linarith)
  refine ⟨q, htq, ?_⟩
  intro s hs hsq
  exact hgap s hs (by linarith)

end Boltzmann.HardSphere
