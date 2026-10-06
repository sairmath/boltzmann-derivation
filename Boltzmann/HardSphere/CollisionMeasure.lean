module

public import Boltzmann.HardSphere.Contact

/-!
# Measure preservation of the hard-sphere collision map

This file upgrades the fixed-normal collision involution to a linear isometry on the
`L²` product of the two velocity spaces.  The canonical equivalence between that `L²`
product and the ordinary product then transports the volume-preservation result back
to the velocity pair used in the collision formula.
-/

@[expose] public section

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

private def phasePairTailReorder {d : ℕ} :
    Boltzmann.Velocity d × (Boltzmann.Position d × Boltzmann.Velocity d) ≃ᵐ
      Boltzmann.Position d × (Boltzmann.Velocity d × Boltzmann.Velocity d) :=
  (MeasurableEquiv.prodAssoc.symm :
      Boltzmann.Velocity d × (Boltzmann.Position d × Boltzmann.Velocity d) ≃ᵐ
        (Boltzmann.Velocity d × Boltzmann.Position d) × Boltzmann.Velocity d) |>.trans
    (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl (Boltzmann.Velocity d))) |>.trans
    MeasurableEquiv.prodAssoc

/-- Reorder two phase points into their two positions followed by their two
velocities. -/
def phasePairReorder {d : ℕ} :
    (Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) ≃ᵐ
      ((Boltzmann.Position d × Boltzmann.Position d) ×
        (Boltzmann.Velocity d × Boltzmann.Velocity d)) :=
  (MeasurableEquiv.prodAssoc :
      (Boltzmann.Position d × Boltzmann.Velocity d) ×
          (Boltzmann.Position d × Boltzmann.Velocity d) ≃ᵐ
        Boltzmann.Position d ×
          (Boltzmann.Velocity d ×
            (Boltzmann.Position d × Boltzmann.Velocity d))) |>.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Boltzmann.Position d))
      phasePairTailReorder) |>.trans
    MeasurableEquiv.prodAssoc.symm

@[simp]
theorem phasePairReorder_apply {d : ℕ}
    (p : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :
    phasePairReorder p = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl

private theorem measurePreserving_phasePairTailReorder {d : ℕ} :
    MeasurePreserving (phasePairTailReorder (d := d)) := by
  have h₁ :=
    (measurePreserving_prodAssoc
      (volume : Measure (Boltzmann.Velocity d))
      (volume : Measure (Boltzmann.Position d))
      (volume : Measure (Boltzmann.Velocity d))).symm
      (MeasurableEquiv.prodAssoc :
        (Boltzmann.Velocity d × Boltzmann.Position d) × Boltzmann.Velocity d ≃ᵐ
          Boltzmann.Velocity d ×
            (Boltzmann.Position d × Boltzmann.Velocity d))
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodComm :
        Boltzmann.Velocity d × Boltzmann.Position d ≃ᵐ
          Boltzmann.Position d × Boltzmann.Velocity d)
      ((volume : Measure (Boltzmann.Velocity d)).prod
        (volume : Measure (Boltzmann.Position d)))
      ((volume : Measure (Boltzmann.Position d)).prod
        (volume : Measure (Boltzmann.Velocity d))) :=
    MeasureTheory.Measure.measurePreserving_swap
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodComm :
          Boltzmann.Velocity d × Boltzmann.Position d ≃ᵐ
            Boltzmann.Position d × Boltzmann.Velocity d)
        (MeasurableEquiv.refl (Boltzmann.Velocity d))) :=
    hswap.prod (MeasurePreserving.id (volume : Measure (Boltzmann.Velocity d)))
  have h₃ := measurePreserving_prodAssoc
    (volume : Measure (Boltzmann.Position d))
    (volume : Measure (Boltzmann.Velocity d))
    (volume : Measure (Boltzmann.Velocity d))
  simpa only [phasePairTailReorder, Measure.volume_eq_prod] using
    (h₁.trans h₂ |>.trans h₃)

/-- Reordering phase-pair coordinates preserves the exact product Lebesgue
volume. -/
theorem measurePreserving_phasePairReorder {d : ℕ} :
    MeasurePreserving (phasePairReorder (d := d)) := by
  have h₁ := measurePreserving_prodAssoc
    (volume : Measure (Boltzmann.Position d))
    (volume : Measure (Boltzmann.Velocity d))
    ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Boltzmann.Position d))
        (phasePairTailReorder (d := d))) :=
    (MeasurePreserving.id (volume : Measure (Boltzmann.Position d))).prod
      measurePreserving_phasePairTailReorder
  have h₃ :=
    (measurePreserving_prodAssoc
      (volume : Measure (Boltzmann.Position d))
      (volume : Measure (Boltzmann.Position d))
      ((volume : Measure (Boltzmann.Velocity d)).prod
        (volume : Measure (Boltzmann.Velocity d)))).symm
      (MeasurableEquiv.prodAssoc :
        (Boltzmann.Position d × Boltzmann.Position d) ×
            (Boltzmann.Velocity d × Boltzmann.Velocity d) ≃ᵐ
          Boltzmann.Position d ×
            (Boltzmann.Position d ×
              (Boltzmann.Velocity d × Boltzmann.Velocity d)))
  simpa only [phasePairReorder, Measure.volume_eq_prod] using
    (h₁.trans h₂ |>.trans h₃)

private def reorderedPhaseCollisionMap {d : ℕ} (ω : Boltzmann.Velocity d) :
    ((Boltzmann.Position d × Boltzmann.Position d) ×
        (Boltzmann.Velocity d × Boltzmann.Velocity d)) →
      ((Boltzmann.Position d × Boltzmann.Position d) ×
        (Boltzmann.Velocity d × Boltzmann.Velocity d)) :=
  fun p => (p.1, collisionMap p.2.1 p.2.2 ω)

private theorem measurePreserving_reorderedPhaseCollisionMap {d : ℕ}
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    MeasurePreserving (reorderedPhaseCollisionMap ω) := by
  have h :=
    (MeasurePreserving.id
      (volume : Measure (Boltzmann.Position d × Boltzmann.Position d))).prod
      (measurePreserving_collisionMap_fixedNormal ω hω)
  change MeasurePreserving
    (Prod.map
      (id : (Boltzmann.Position d × Boltzmann.Position d) →
        (Boltzmann.Position d × Boltzmann.Position d))
      (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d =>
        collisionMap p.1 p.2 ω))
  simpa only [Measure.volume_eq_prod] using h

/-- The complete two-particle phase-space jump in equation (1.2) preserves
Lebesgue volume, including both unchanged positions. -/
theorem measurePreserving_phaseCollisionMap_fixedNormal {d : ℕ}
    (ω : Boltzmann.Velocity d) (hω : ‖ω‖ = 1) :
    MeasurePreserving
      (fun p : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d =>
        phaseCollisionMap p.1 p.2 ω) := by
  have h := (measurePreserving_phasePairReorder (d := d)).symm phasePairReorder |>.comp
    ((measurePreserving_reorderedPhaseCollisionMap ω hω).comp
      measurePreserving_phasePairReorder)
  refine h.congr (measurable_phaseCollisionMap_fixedNormal ω) ?_
  filter_upwards [] with p
  rcases p with ⟨⟨x, v⟩, ⟨x₁, v₁⟩⟩
  rfl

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
