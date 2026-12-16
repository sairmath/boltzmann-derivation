module

public import Boltzmann.HardSphere.BFKNondegeneracy
public import Boltzmann.HardSphere.BFKReflectionLength
public import Boltzmann.HardSphere.Collision

/-!
# Hard-sphere collisions are Euclidean supporting reflections

This module identifies the actual two-particle update in equation (1.14)
with an orthogonal reflection in the Euclidean configuration space used in
`BFK.tex`. The normal has entries `ω / √2` and `-ω / √2`. The resulting
support and incoming laws instantiate the finite reflected-path estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open scoped InnerProductSpace BigOperators

/-- The outward configuration-space normal of the collision cylinder. -/
def collisionCylinderNormal {N d : ℕ} (i j : Fin N)
    (ω : Boltzmann.Velocity d) : Configuration N d :=
  (Real.sqrt 2)⁻¹ • (PiLp.single 2 i ω - PiLp.single 2 j ω)

/-- The actual pair collision update, with all other velocities unchanged. -/
def configurationCollision {N d : ℕ} (i j : Fin N)
    (ω : Boltzmann.Velocity d) (v : Configuration N d) : Configuration N d :=
  WithLp.toLp 2 (fun k => if k = i then postVelocity (v i) (v j) ω
    else if k = j then postPartnerVelocity (v i) (v j) ω else v k)

/-- Reversing the representative of the unordered pair, together with its
physical normal, leaves the configuration-space normal unchanged. -/
theorem collisionCylinderNormal_swap_neg {N d : ℕ} (i j : Fin N)
    (ω : Boltzmann.Velocity d) :
    collisionCylinderNormal j i (-ω) = collisionCylinderNormal i j ω := by
  simp only [collisionCylinderNormal, PiLp.single_neg, neg_sub_neg]

private theorem inner_configuration_single {N d : ℕ}
    (v : Configuration N d) (i : Fin N) (ω : Boltzmann.Velocity d) :
    ⟪v, PiLp.single 2 i ω⟫_ℝ = ⟪v i, ω⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [PiLp.single_apply, apply_ite]

private theorem inv_sqrt_two_identity :
    2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
  nlinarith

/-- Inner product with the configuration normal is the actual pair collision
coefficient divided by `√2`. -/
theorem inner_collisionCylinderNormal {N d : ℕ}
    (v : Configuration N d) (i j : Fin N) (ω : Boltzmann.Velocity d) :
    ⟪v, collisionCylinderNormal i j ω⟫_ℝ =
      (Real.sqrt 2)⁻¹ * collisionCoefficient (v i) (v j) ω := by
  rw [collisionCylinderNormal, real_inner_smul_right, inner_sub_right,
    inner_configuration_single, inner_configuration_single]
  simp only [collisionCoefficient, inner_sub_left]

/-- Distinct particle indices and a unit physical normal give a unit
configuration-space normal. -/
theorem norm_collisionCylinderNormal {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    ‖collisionCylinderNormal i j ω‖ = 1 := by
  have he : ⟪collisionCylinderNormal i j ω, collisionCylinderNormal i j ω⟫_ℝ = 1 := by
    rw [inner_collisionCylinderNormal]
    simp only [collisionCylinderNormal, PiLp.smul_apply, PiLp.sub_apply,
      PiLp.single_eq_same, PiLp.single_eq_of_ne 2 hij, PiLp.single_eq_of_ne 2 hij.symm,
      sub_zero, zero_sub, smul_neg, collisionCoefficient, inner_sub_left,
      real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq, hω,
      one_pow, mul_one]
    nlinarith [inv_sqrt_two_identity]
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (collisionCylinderNormal i j ω)]

/-- A point in the cylinder lies in the inward supporting half-space at a
unit-distance contact. This includes comparison points on the boundary. -/
theorem collisionCylinder_support {N d : ℕ} (x g : Configuration N d)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (contact : x i - x j = ω) (hg : g ∈ cylinder i j) :
    ⟪g - x, collisionCylinderNormal i j ω⟫_ℝ ≤ 0 := by
  rw [inner_collisionCylinderNormal]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  have hc : (g - x) i - (g - x) j = (g i - g j) - ω := by
    rw [← contact]
    simp only [PiLp.sub_apply]
    abel
  rw [collisionCoefficient, hc, inner_sub_left, real_inner_self_eq_norm_sq, hω]
  have hi := real_inner_le_norm (g i - g j) ω
  rw [hω, mul_one] at hi
  change ‖g i - g j‖ ≤ 1 at hg
  linarith

/-- A strict cylinder-interior point gives strict supporting separation. -/
theorem collisionCylinder_strict_support {N d : ℕ} (x g : Configuration N d)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (contact : x i - x j = ω) (hg : ‖g i - g j‖ < 1) :
    ⟪g - x, collisionCylinderNormal i j ω⟫_ℝ < 0 := by
  rw [inner_collisionCylinderNormal]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hc : (g - x) i - (g - x) j = (g i - g j) - ω := by
    rw [← contact]
    simp only [PiLp.sub_apply]
    abel
  rw [collisionCoefficient, hc, inner_sub_left, real_inner_self_eq_norm_sq, hω]
  have hi := real_inner_le_norm (g i - g j) ω
  rw [hω, mul_one] at hi
  linarith

/-- The physical incoming sign is exactly the inward sign for the
configuration-space normal. -/
theorem collisionCylinder_incoming_iff {N d : ℕ} (v : Configuration N d)
    (i j : Fin N) (ω : Boltzmann.Velocity d) :
    ⟪v, collisionCylinderNormal i j ω⟫_ℝ ≤ 0 ↔
      collisionCoefficient (v i) (v j) ω ≤ 0 := by
  rw [inner_collisionCylinderNormal]
  have hp : 0 < (Real.sqrt 2)⁻¹ := by positivity
  constructor
  · intro h
    nlinarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hp.le h

/-- Equation (1.14), applied to an actual pair of entries, is precisely the
specular reflection in the configuration normal. -/
theorem configurationCollision_eq_reflection {N d : ℕ}
    (v : Configuration N d) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) :
    configurationCollision i j ω v = v -
      (2 * ⟪v, collisionCylinderNormal i j ω⟫_ℝ) • collisionCylinderNormal i j ω := by
  rw [inner_collisionCylinderNormal]
  have hc : (2 * ((Real.sqrt 2)⁻¹ * collisionCoefficient (v i) (v j) ω)) *
      (Real.sqrt 2)⁻¹ = collisionCoefficient (v i) (v j) ω := by
    calc
      _ = (2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
        collisionCoefficient (v i) (v j) ω := by ring
      _ = collisionCoefficient (v i) (v j) ω := by rw [inv_sqrt_two_identity, one_mul]
  apply PiLp.ext
  intro k
  by_cases hki : k = i
  · subst k
    simp [configurationCollision, collisionCylinderNormal, hij, postVelocity,
      smul_smul, hc]
  · by_cases hkj : k = j
    · subst k
      simp [configurationCollision, collisionCylinderNormal, hij.symm,
        postPartnerVelocity, smul_smul, hc]
    · simp [configurationCollision, collisionCylinderNormal, hki, hkj]

/-- The actual pair update is independent of the chosen orientation of the
unordered physical particle pair. -/
theorem configurationCollision_swap_neg {N d : ℕ}
    (v : Configuration N d) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) :
    configurationCollision j i (-ω) v = configurationCollision i j ω v := by
  rw [configurationCollision_eq_reflection v j i hij.symm (-ω),
    configurationCollision_eq_reflection v i j hij ω, collisionCylinderNormal_swap_neg]

/-- The configuration collision preserves the genuine Euclidean norm of the
whole velocity vector. -/
theorem norm_configurationCollision {N d : ℕ} (v : Configuration N d)
    (i j : Fin N) (hij : i ≠ j) (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    ‖configurationCollision i j ω v‖ = ‖v‖ := by
  rw [configurationCollision_eq_reflection v i j hij ω]
  have he : ‖v - (2 * ⟪v, collisionCylinderNormal i j ω⟫_ℝ) •
      collisionCylinderNormal i j ω‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_collisionCylinderNormal i j hij ω hω,
      mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  nlinarith [norm_nonneg v,
    norm_nonneg (v - (2 * ⟪v, collisionCylinderNormal i j ω⟫_ℝ) •
      collisionCylinderNormal i j ω)]

/-- An actual velocity change has a nonzero collision
coefficient; the incoming weak inequality therefore becomes strict. -/
theorem collisionCylinder_strict_incoming_of_change {N d : ℕ}
    (v : Configuration N d) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d)
    (incoming : collisionCoefficient (v i) (v j) ω ≤ 0)
    (change : configurationCollision i j ω v ≠ v) :
    ⟪v, collisionCylinderNormal i j ω⟫_ℝ < 0 := by
  have hne : collisionCoefficient (v i) (v j) ω ≠ 0 := by
    intro he
    apply change
    rw [configurationCollision_eq_reflection v i j hij ω, inner_collisionCylinderNormal, he]
    simp
  rw [inner_collisionCylinderNormal]
  exact mul_neg_of_pos_of_neg (by positivity) (lt_of_le_of_ne incoming hne)

/-- Every point strictly before a strictly incoming contact, on the same
free flight, has positive distance from that collision cylinder. This is
the positivity needed when choosing the strict-interior comparison point
between successive collision blocks. -/
theorem infDist_cylinder_pos_before_contact {N d : ℕ}
    (x v : Configuration N d) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1)
    (contact : x i - x j = ω)
    (incoming : collisionCoefficient (v i) (v j) ω < 0)
    {s : ℝ} (hs : 0 < s) :
    0 < Metric.infDist (x - s • v) (cylinder i j) := by
  let y := x - s • v
  have hy : y i - y j = ω - s • (v i - v j) := by
    dsimp [y]
    rw [← contact]
    module
  have hi := real_inner_le_norm (y i - y j) ω
  rw [hω, mul_one, hy, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hω] at hi
  have hq : s * collisionCoefficient (v i) (v j) ω < 0 := mul_neg_of_pos_of_neg hs incoming
  have hp := pair_norm_le_one_add_two_infDist y i j
  rw [hy] at hp
  dsimp [collisionCoefficient] at hq
  change 0 < Metric.infDist y (cylinder i j)
  nlinarith

/-- The geometric BFK length estimate instantiated by actual hard-sphere
pair updates and actual collision-cylinder membership. There are `n`
collisions and `n + 1` free-flight edges. -/
theorem finite_hardSphere_path_length_le {N d : ℕ}
    (n : ℕ) (x velocity : ℕ → Configuration N d) (length : ℕ → ℝ)
    (first second : ℕ → Fin N) (ω : ℕ → Boltzmann.Velocity d)
    (g : Configuration N d)
    (unit : ∀ k ≤ n, ‖velocity k‖ = 1)
    (nonneg : ∀ k ≤ n, 0 ≤ length k)
    (step : ∀ k ≤ n, x (k + 1) = x k + length k • velocity k)
    (distinct : ∀ k < n, first k ≠ second k)
    (normalUnit : ∀ k < n, ‖ω k‖ = 1)
    (contact : ∀ k < n, x (k + 1) (first k) - x (k + 1) (second k) = ω k)
    (incoming : ∀ k < n,
      collisionCoefficient (velocity k (first k)) (velocity k (second k)) (ω k) ≤ 0)
    (collision : ∀ k < n, velocity (k + 1) =
      configurationCollision (first k) (second k) (ω k) (velocity k))
    (common : ∀ k < n, g ∈ cylinder (first k) (second k)) :
    ∑ k ∈ Finset.range (n + 1), dist (x k) (x (k + 1)) ≤
      dist (x 0) g + dist g (x (n + 1)) := by
  apply finite_specular_path_length_le n x velocity
    (fun k => collisionCylinderNormal (first k) (second k) (ω k)) length g unit nonneg step
  · intro k hk
    exact (collisionCylinder_incoming_iff _ _ _ _).2 (incoming k hk)
  · intro k hk
    exact collisionCylinder_support _ _ _ _ _ (normalUnit k hk) (contact k hk) (common k hk)
  · intro k hk
    rw [collision k hk]
    exact configurationCollision_eq_reflection _ _ _ (distinct k hk) _

end Boltzmann.HardSphere.BFK
