module

public import Boltzmann.Basic.Measure
public import Boltzmann.HardSphere.Collision
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The collision reflection preserves phase-space volume

Locked source: arXiv:2408.07818v3, equation (1.2), printed page 3; Appendix A.

At a collision of particles `i` and `j` with unit normal `ω`, the velocities
are updated by equation (1.2) and the positions are unchanged.  For a fixed
unit normal the velocity update is a linear involution of the velocity
configuration space, so its determinant is `±1` and it preserves Lebesgue
measure.  When the normal depends measurably on the positions, as it does
along the hard-sphere flow (`ω = (x_i - x_j)/ε`), the resulting map of the
full configuration is a skew product over the identity on positions and is
again measure preserving.  This is the second building block of Liouville's
theorem for the hard-sphere flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Measure
open scoped InnerProductSpace

noncomputable section

variable {d N : ℕ}

/-! ## Linearity of equation (1.2) in the velocities -/

theorem collisionCoefficient_add (v v' v₁ v₁' ω : Boltzmann.Velocity d) :
    collisionCoefficient (v + v') (v₁ + v₁') ω =
      collisionCoefficient v v₁ ω + collisionCoefficient v' v₁' ω := by
  unfold collisionCoefficient
  rw [← inner_add_left]
  congr 1
  abel

theorem collisionCoefficient_smul (c : ℝ) (v v₁ ω : Boltzmann.Velocity d) :
    collisionCoefficient (c • v) (c • v₁) ω = c * collisionCoefficient v v₁ ω := by
  unfold collisionCoefficient
  rw [← smul_sub, real_inner_smul_left]

theorem postVelocity_add (v v' v₁ v₁' ω : Boltzmann.Velocity d) :
    postVelocity (v + v') (v₁ + v₁') ω = postVelocity v v₁ ω + postVelocity v' v₁' ω := by
  unfold postVelocity
  rw [collisionCoefficient_add, add_smul]
  abel

theorem postVelocity_smul (c : ℝ) (v v₁ ω : Boltzmann.Velocity d) :
    postVelocity (c • v) (c • v₁) ω = c • postVelocity v v₁ ω := by
  unfold postVelocity
  rw [collisionCoefficient_smul, mul_smul, smul_sub]

theorem postPartnerVelocity_add (v v' v₁ v₁' ω : Boltzmann.Velocity d) :
    postPartnerVelocity (v + v') (v₁ + v₁') ω =
      postPartnerVelocity v v₁ ω + postPartnerVelocity v' v₁' ω := by
  unfold postPartnerVelocity
  rw [collisionCoefficient_add, add_smul]
  abel

theorem postPartnerVelocity_smul (c : ℝ) (v v₁ ω : Boltzmann.Velocity d) :
    postPartnerVelocity (c • v) (c • v₁) ω = c • postPartnerVelocity v v₁ ω := by
  unfold postPartnerVelocity
  rw [collisionCoefficient_smul, mul_smul, smul_add]

/-! ## The velocity reflection of a pair -/

/-- Equation (1.2) applied to the pair `(i, j)` of a velocity configuration,
with the normal `ω`. -/
def velocityReflection (i j : Fin N) (ω : Boltzmann.Velocity d)
    (w : Fin N → Boltzmann.Velocity d) : Fin N → Boltzmann.Velocity d :=
  fun k =>
    if k = i then postVelocity (w i) (w j) ω
    else if k = j then postPartnerVelocity (w i) (w j) ω
    else w k

theorem velocityReflection_apply_self (i j : Fin N) (ω : Boltzmann.Velocity d)
    (w : Fin N → Boltzmann.Velocity d) :
    velocityReflection i j ω w i = postVelocity (w i) (w j) ω := by
  simp [velocityReflection]

theorem velocityReflection_apply_partner {i j : Fin N} (hij : i ≠ j)
    (ω : Boltzmann.Velocity d) (w : Fin N → Boltzmann.Velocity d) :
    velocityReflection i j ω w j = postPartnerVelocity (w i) (w j) ω := by
  simp [velocityReflection, hij.symm]

theorem velocityReflection_apply_of_ne {i j k : Fin N} (hki : k ≠ i) (hkj : k ≠ j)
    (ω : Boltzmann.Velocity d) (w : Fin N → Boltzmann.Velocity d) :
    velocityReflection i j ω w k = w k := by
  simp [velocityReflection, hki, hkj]

/-- For a unit normal the pair reflection is an involution. -/
theorem velocityReflection_twice {i j : Fin N} (hij : i ≠ j)
    {ω : Boltzmann.Velocity d} (hω : ‖ω‖ = 1) (w : Fin N → Boltzmann.Velocity d) :
    velocityReflection i j ω (velocityReflection i j ω w) = w := by
  funext k
  by_cases hki : k = i
  · subst hki
    rw [velocityReflection_apply_self, velocityReflection_apply_self,
      velocityReflection_apply_partner hij]
    exact postVelocity_twice (w k) (w j) ω hω
  · by_cases hkj : k = j
    · subst hkj
      rw [velocityReflection_apply_partner hij, velocityReflection_apply_self,
        velocityReflection_apply_partner hij]
      exact postPartnerVelocity_twice (w i) (w k) ω hω
    · rw [velocityReflection_apply_of_ne hki hkj, velocityReflection_apply_of_ne hki hkj]

/-- The pair reflection as a linear map of the velocity configuration space. -/
def velocityReflectionLinear (i j : Fin N) (ω : Boltzmann.Velocity d) :
    (Fin N → Boltzmann.Velocity d) →ₗ[ℝ] (Fin N → Boltzmann.Velocity d) where
  toFun := velocityReflection i j ω
  map_add' w w' := by
    funext k
    simp only [velocityReflection, Pi.add_apply]
    split_ifs
    · exact postVelocity_add _ _ _ _ _
    · exact postPartnerVelocity_add _ _ _ _ _
    · rfl
  map_smul' c w := by
    funext k
    simp only [velocityReflection, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · exact postVelocity_smul _ _ _ _
    · exact postPartnerVelocity_smul _ _ _ _
    · rfl

theorem velocityReflectionLinear_apply (i j : Fin N) (ω : Boltzmann.Velocity d)
    (w : Fin N → Boltzmann.Velocity d) :
    velocityReflectionLinear i j ω w = velocityReflection i j ω w :=
  rfl

theorem velocityReflectionLinear_comp_self {i j : Fin N} (hij : i ≠ j)
    {ω : Boltzmann.Velocity d} (hω : ‖ω‖ = 1) :
    (velocityReflectionLinear i j ω).comp (velocityReflectionLinear i j ω) = LinearMap.id := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, velocityReflectionLinear_apply, LinearMap.id_apply]
  exact velocityReflection_twice hij hω w

/-- **An involution has determinant `±1`.** -/
theorem velocityReflectionLinear_det_mul_self {i j : Fin N} (hij : i ≠ j)
    {ω : Boltzmann.Velocity d} (hω : ‖ω‖ = 1) :
    LinearMap.det (velocityReflectionLinear i j ω) *
      LinearMap.det (velocityReflectionLinear i j ω) = 1 := by
  rw [← LinearMap.det_comp, velocityReflectionLinear_comp_self hij hω, LinearMap.det_id]

theorem velocityReflectionLinear_abs_det {i j : Fin N} (hij : i ≠ j)
    {ω : Boltzmann.Velocity d} (hω : ‖ω‖ = 1) :
    |LinearMap.det (velocityReflectionLinear i j ω)| = 1 := by
  rcases mul_self_eq_one_iff.mp (velocityReflectionLinear_det_mul_self hij hω) with h | h <;>
    simp [h]

theorem measurable_velocityReflection (i j : Fin N) (ω : Boltzmann.Velocity d) :
    Measurable (velocityReflection (d := d) i j ω) := by
  have hpair : Measurable fun w : Fin N → Boltzmann.Velocity d =>
      collisionMap (w i) (w j) ω := by
    have hproj : Measurable fun w : Fin N → Boltzmann.Velocity d => (w i, w j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (measurable_collisionMap_fixedNormal ω).comp hproj
  refine measurable_pi_lambda _ fun k => ?_
  unfold velocityReflection
  split_ifs
  · exact hpair.fst
  · exact hpair.snd
  · exact measurable_pi_apply k

/-- **The velocity reflection preserves volume** for a unit normal. -/
theorem measurePreserving_velocityReflection {i j : Fin N} (hij : i ≠ j)
    {ω : Boltzmann.Velocity d} (hω : ‖ω‖ = 1) :
    MeasurePreserving (velocityReflection (d := d) i j ω)
      (volume : Measure (Fin N → Boltzmann.Velocity d))
      (volume : Measure (Fin N → Boltzmann.Velocity d)) := by
  refine ⟨measurable_velocityReflection i j ω, ?_⟩
  have hdet : LinearMap.det (velocityReflectionLinear (N := N) i j ω) ≠ 0 := by
    intro h
    have := velocityReflectionLinear_det_mul_self hij hω
    rw [h, mul_zero] at this
    exact zero_ne_one this
  have hmap := map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Fin N → Boltzmann.Velocity d)) hdet
  change Measure.map (velocityReflectionLinear i j ω) volume = volume
  rw [hmap, abs_inv, velocityReflectionLinear_abs_det hij hω, inv_one, ENNReal.ofReal_one,
    one_smul]

/-! ## Position-dependent normals -/

/-- The collision reflection of the pair `(i, j)` on a split configuration,
with a normal read off the positions. -/
def splitCollisionReflection (i j : Fin N)
    (normal : (Fin N → Boltzmann.Position d) → Boltzmann.Velocity d)
    (p : (Fin N → Boltzmann.Position d) × (Fin N → Boltzmann.Velocity d)) :
    (Fin N → Boltzmann.Position d) × (Fin N → Boltzmann.Velocity d) :=
  (p.1, velocityReflection i j (normal p.1) p.2)

theorem measurable_uncurry_velocityReflection (i j : Fin N)
    {normal : (Fin N → Boltzmann.Position d) → Boltzmann.Velocity d}
    (hnormal : Measurable normal) :
    Measurable (Function.uncurry fun x (w : Fin N → Boltzmann.Velocity d) =>
      velocityReflection (d := d) i j (normal x) w) := by
  have hpair : Measurable fun p : (Fin N → Boltzmann.Position d) × (Fin N → Boltzmann.Velocity d) =>
      collisionMap (p.2 i) (p.2 j) (normal p.1) := by
    have hproj : Measurable fun p : (Fin N → Boltzmann.Position d) ×
        (Fin N → Boltzmann.Velocity d) => ((p.2 i, p.2 j), normal p.1) :=
      (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd)).prodMk (hnormal.comp measurable_fst)
    exact measurable_collisionMap.comp hproj
  refine measurable_pi_lambda _ fun k => ?_
  unfold velocityReflection
  dsimp only [Function.uncurry]
  split_ifs
  · exact hpair.fst
  · exact hpair.snd
  · exact (measurable_pi_apply k).comp measurable_snd

/-- **The collision reflection with a measurable unit normal preserves the
product volume** on the split configuration carrier. -/
theorem measurePreserving_splitCollisionReflection {i j : Fin N} (hij : i ≠ j)
    {normal : (Fin N → Boltzmann.Position d) → Boltzmann.Velocity d}
    (hnormal : Measurable normal) (hunit : ∀ x, ‖normal x‖ = 1) :
    MeasurePreserving (splitCollisionReflection (d := d) i j normal)
      ((volume : Measure (Fin N → Boltzmann.Position d)).prod
        (volume : Measure (Fin N → Boltzmann.Velocity d)))
      ((volume : Measure (Fin N → Boltzmann.Position d)).prod
        (volume : Measure (Fin N → Boltzmann.Velocity d))) :=
  (MeasurePreserving.id _).skew_product
    (g := fun x w => velocityReflection i j (normal x) w)
    (measurable_uncurry_velocityReflection i j hnormal)
    (Filter.Eventually.of_forall fun x =>
      (measurePreserving_velocityReflection hij (hunit x)).map_eq)

/-- The collision reflection of the pair `(i, j)` on the configuration
carrier, with a normal read off the positions. -/
def configurationCollisionReflection (i j : Fin N)
    (normal : (Fin N → Boltzmann.Position d) → Boltzmann.Velocity d)
    (z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  fun k => ((z k).1, velocityReflection i j (normal fun l => (z l).1) (fun l => (z l).2) k)

theorem configurationCollisionReflection_eq (i j : Fin N)
    (normal : (Fin N → Boltzmann.Position d) → Boltzmann.Velocity d) :
    configurationCollisionReflection (d := d) i j normal =
      (MeasurableEquiv.arrowProdEquivProdArrow (Boltzmann.Position d) (Boltzmann.Velocity d)
          (Fin N)).symm ∘
        splitCollisionReflection i j normal ∘
          MeasurableEquiv.arrowProdEquivProdArrow (Boltzmann.Position d) (Boltzmann.Velocity d)
            (Fin N) := by
  funext z k
  rfl

/-- **The collision reflection preserves `N`-particle phase volume.** -/
theorem measurePreserving_configurationCollisionReflection {i j : Fin N} (hij : i ≠ j)
    {normal : (Fin N → Boltzmann.Position d) → Boltzmann.Velocity d}
    (hnormal : Measurable normal) (hunit : ∀ x, ‖normal x‖ = 1) :
    MeasurePreserving (configurationCollisionReflection (d := d) i j normal)
      (volume : Measure (Boltzmann.Configuration d N))
      (volume : Measure (Boltzmann.Configuration d N)) := by
  rw [configurationCollisionReflection_eq]
  have hsplit := volume_measurePreserving_arrowProdEquivProdArrow
    (Boltzmann.Position d) (Boltzmann.Velocity d) (Fin N)
  exact hsplit.symm.comp
    ((measurePreserving_splitCollisionReflection hij hnormal hunit).comp hsplit)

end

end Boltzmann.HardSphere
