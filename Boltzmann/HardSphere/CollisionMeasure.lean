import Boltzmann.HardSphere.Collision

/-!
# Measure preservation of the hard-sphere collision map

This file upgrades the fixed-normal collision involution to a linear isometry on the
`L²` product of the two velocity spaces.  The canonical equivalence between that `L²`
product and the ordinary product then transports the volume-preservation result back
to the velocity pair used in the collision formula.
-/

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- For a fixed normal, the hard-sphere collision formula is a real linear map on
ordered velocity pairs. -/
def collisionLinearMap {d : ℕ} (ω : Boltzmann.Velocity d) :
    (Boltzmann.Velocity d × Boltzmann.Velocity d) →ₗ[ℝ]
      (Boltzmann.Velocity d × Boltzmann.Velocity d) where
  toFun p := collisionMap p.1 p.2 ω
  map_add' p q := by
    apply Prod.ext <;>
      simp [collisionMap, postVelocity, postPartnerVelocity, collisionCoefficient,
        inner_add_left, inner_sub_left] <;>
      module
  map_smul' c p := by
    apply Prod.ext <;>
      simp [collisionMap, postVelocity, postPartnerVelocity, collisionCoefficient,
        ← smul_sub, real_inner_smul_left, mul_smul]

@[simp]
theorem collisionLinearMap_apply {d : ℕ} (ω : Boltzmann.Velocity d)
    (p : Boltzmann.Velocity d × Boltzmann.Velocity d) :
    collisionLinearMap ω p = collisionMap p.1 p.2 ω := rfl

/-- For a unit normal, the collision linear map is an involution. -/
theorem collisionLinearMap_involutive {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) : Function.Involutive (collisionLinearMap ω) := by
  rintro ⟨v, v₁⟩
  exact collisionMap_twice v v₁ ω hω

/-- The fixed-unit-normal collision transformation as a real linear equivalence. -/
def collisionLinearEquiv {d : ℕ} (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    (Boltzmann.Velocity d × Boltzmann.Velocity d) ≃ₗ[ℝ]
      (Boltzmann.Velocity d × Boltzmann.Velocity d) :=
  LinearEquiv.ofInvolutive (collisionLinearMap ω) (collisionLinearMap_involutive ω hω)

@[simp]
theorem collisionLinearEquiv_apply {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) (p : Boltzmann.Velocity d × Boltzmann.Velocity d) :
    collisionLinearEquiv ω hω p = collisionMap p.1 p.2 ω := rfl

/-- Conjugate the collision equivalence to the `L²` product norm. -/
def collisionL2LinearEquiv {d : ℕ} (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    WithLp 2 (Boltzmann.Velocity d × Boltzmann.Velocity d) ≃ₗ[ℝ]
      WithLp 2 (Boltzmann.Velocity d × Boltzmann.Velocity d) :=
  (WithLp.linearEquiv 2 ℝ _).trans
    ((collisionLinearEquiv ω hω).trans (WithLp.linearEquiv 2 ℝ _).symm)

@[simp]
theorem collisionL2LinearEquiv_apply {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1)
    (p : WithLp 2 (Boltzmann.Velocity d × Boltzmann.Velocity d)) :
    collisionL2LinearEquiv ω hω p =
      WithLp.toLp 2 (collisionMap p.fst p.snd ω) := rfl

/-- Energy conservation is exactly norm preservation on the `L²` product. -/
def collisionL2LinearIsometryEquiv {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) :
    WithLp 2 (Boltzmann.Velocity d × Boltzmann.Velocity d) ≃ₗᵢ[ℝ]
      WithLp 2 (Boltzmann.Velocity d × Boltzmann.Velocity d) :=
  { collisionL2LinearEquiv ω hω with
    norm_map' := by
      intro p
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      exact postCollision_energy p.fst p.snd ω hω }

@[simp]
theorem collisionL2LinearIsometryEquiv_apply {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1)
    (p : WithLp 2 (Boltzmann.Velocity d × Boltzmann.Velocity d)) :
    collisionL2LinearIsometryEquiv ω hω p =
      WithLp.toLp 2 (collisionMap p.fst p.snd ω) := rfl

/-- The collision map, packaged as a measurable involutive equivalence. -/
def collisionMeasurableEquiv {d : ℕ} (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    (Boltzmann.Velocity d × Boltzmann.Velocity d) ≃ᵐ
      (Boltzmann.Velocity d × Boltzmann.Velocity d) :=
  MeasurableEquiv.ofInvolutive
    (fun p => collisionMap p.1 p.2 ω)
    (by
      rintro ⟨v, v₁⟩
      exact collisionMap_twice v v₁ ω hω)
    (measurable_collisionMap_fixedNormal ω)

@[simp]
theorem collisionMeasurableEquiv_apply {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) (p : Boltzmann.Velocity d × Boltzmann.Velocity d) :
    collisionMeasurableEquiv ω hω p = collisionMap p.1 p.2 ω := rfl

/-- The original collision map preserves the canonical product Lebesgue volume. -/
theorem measurePreserving_collisionMap_fixedNormal {d : ℕ}
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    MeasurePreserving
      (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
        collisionMap p.1 p.2 ω) := by
  have h :=
    (WithLp.volume_preserving_ofLp (Boltzmann.Velocity d) (Boltzmann.Velocity d)).comp
      ((collisionL2LinearIsometryEquiv ω hω).measurePreserving.comp
        (WithLp.volume_preserving_toLp (Boltzmann.Velocity d) (Boltzmann.Velocity d)))
  simpa [Function.comp_def] using h

/-- The measurable collision equivalence preserves product Lebesgue volume. -/
theorem measurePreserving_collisionMeasurableEquiv {d : ℕ}
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    MeasurePreserving (collisionMeasurableEquiv ω hω) := by
  change MeasurePreserving
    (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d => collisionMap p.1 p.2 ω)
  exact measurePreserving_collisionMap_fixedNormal ω hω

/-- Pushforward by a fixed-unit-normal collision leaves product Lebesgue volume unchanged. -/
theorem map_collisionMap_volume {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) :
    Measure.map
        (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
          collisionMap p.1 p.2 ω)
        volume = volume :=
  (measurePreserving_collisionMap_fixedNormal ω hω).map_eq

/-- Measurable sets have the same volume as their collision preimages. -/
theorem volume_preimage_collisionMap {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1)
    {s : Set (Boltzmann.Velocity d × Boltzmann.Velocity d)} (hs : MeasurableSet s) :
    volume
        ((fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
          collisionMap p.1 p.2 ω) ⁻¹' s) = volume s :=
  (measurePreserving_collisionMap_fixedNormal ω hω).measure_preimage
    hs.nullMeasurableSet

/-- Change of variables under collision for arbitrary nonnegative integrands. -/
theorem lintegral_collisionMap {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1)
    (f : (Boltzmann.Velocity d × Boltzmann.Velocity d) → ℝ≥0∞) :
    (∫⁻ (p : Boltzmann.Velocity d × Boltzmann.Velocity d),
      f (collisionMap p.1 p.2 ω) ∂volume) = ∫⁻ p, f p ∂volume := by
  exact (measurePreserving_collisionMeasurableEquiv ω hω).lintegral_comp_emb
    (collisionMeasurableEquiv ω hω).measurableEmbedding f

/-- Bochner change of variables under collision, with no extra measurability hypothesis on
the integrand because the collision map is a measurable equivalence. -/
theorem integral_collisionMap {d : ℕ} (ω : Boltzmann.Velocity d)
    (hω : ‖ω‖ = 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Boltzmann.Velocity d × Boltzmann.Velocity d) → E) :
    (∫ (p : Boltzmann.Velocity d × Boltzmann.Velocity d),
      f (collisionMap p.1 p.2 ω) ∂volume) = ∫ p, f p ∂volume := by
  exact (measurePreserving_collisionMeasurableEquiv ω hω).integral_comp'
    (f := collisionMeasurableEquiv ω hω) f

end

end Boltzmann.HardSphere
