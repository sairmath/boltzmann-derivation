module

public import Boltzmann.HardSphere.NativePerpendicularBallVolume

/-!
# The actual left native zero-offset incidence measure


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed page 82.
The left incidence measure is the genuine pushforward of native sphere
volume times one fixed native perpendicular volume by the proved normal
reflection. Its integral formula retains the SAME arbitrary measurable
paired test, including infinite values.

Compact finiteness is proved from the compact velocity projection and
the reflection's exact norm preservation: the preimage lies in native
sphere times a native closed ball. No continuity of the normal-dependent
reflection or properness of the pushforward map is presumed. The usual
locally compact instance consequently also gives local finiteness.

For d >= 2 the zero-velocity fiber is null, by the existing radius-zero
native perpendicular ball formula. This uses positive perpendicular
dimension, not non-atomicity of its sphere: the genuine S0 sphere in
dimension two is left unchanged. No right incidence measure, equator
reciprocity, conditional source or Jacobian law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeZeroOffsetLeftMeasure

open MeasureTheory Set MeasurableNormalReflection
open scoped ENNReal

noncomputable section

/-- The actual native left incidence pushforward on the full paired
normal/velocity carrier, using a fixed intrinsic reference fiber. -/
def incidenceMeasure {d : ℕ} (omega0 : CollisionNormal d) :
    Measure (CollisionNormal d × Velocity d) :=
  ((collisionSphereMeasure d).prod
    (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)).map
      (fun p : CollisionNormal d × (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ =>
        (p.1, (perpendicularReflection omega0 p.1 p.2 : Velocity d)))

private theorem measurable_realization {d : ℕ} (omega0 : CollisionNormal d) :
    Measurable
      (fun p : CollisionNormal d × (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ =>
        (p.1, (perpendicularReflection omega0 p.1 p.2 : Velocity d))) :=
  measurable_fst.prodMk (measurable_perpendicularReflection omega0)

/-- The pushforward integrates the SAME measurable paired test over the
literal native perpendicular volume at every actual normal. -/
theorem lintegral_incidenceMeasure {d : ℕ} (omega0 : CollisionNormal d)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F p ∂incidenceMeasure omega0) =
      ∫⁻ eta : CollisionNormal d,
        (∫⁻ w : ↥((Submodule.span ℝ {(eta : Velocity d)})ᗮ),
          F (eta, (w : Velocity d))) ∂collisionSphereMeasure d := by
  have realized : Measurable
      (fun p : CollisionNormal d × (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ =>
        F (p.1, (perpendicularReflection omega0 p.1 p.2 : Velocity d))) := by
    simpa only [Function.comp_def] using hF.comp (measurable_realization omega0)
  rw [incidenceMeasure, lintegral_map hF (measurable_realization omega0),
    lintegral_prod _ realized.aemeasurable]
  apply lintegral_congr
  intro eta
  exact (measurePreserving_perpendicularReflection omega0 eta).lintegral_comp
    (hF.comp (measurable_const.prodMk measurable_subtype_coe))

/-- Actual compact finiteness follows from a native ball bound. On this
locally compact paired space it also supplies IsLocallyFiniteMeasure
through the standard measure-theory instance. -/
instance isFiniteMeasureOnCompacts_incidenceMeasure {d : ℕ}
    (omega0 : CollisionNormal d) :
    IsFiniteMeasureOnCompacts (incidenceMeasure omega0) where
  lt_top_of_isCompact {C} compactC := by
    obtain ⟨R, _positiveR, radius⟩ :=
      (compactC.image continuous_snd).isBounded.exists_pos_norm_le
    rw [incidenceMeasure, Measure.map_apply (measurable_realization omega0)
      compactC.measurableSet]
    have contained :
        (fun p : CollisionNormal d × (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ =>
          (p.1, (perpendicularReflection omega0 p.1 p.2 : Velocity d))) ⁻¹' C ⊆
        Set.univ ×ˢ Metric.closedBall
          (0 : (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ) R := by
      intro p member
      refine ⟨Set.mem_univ _, ?_⟩
      have bounded : ‖(perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ ≤ R :=
        radius _ ⟨_, member, rfl⟩
      have normRead : ‖(perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ =
          ‖p.2‖ := (perpendicularReflection omega0 p.1).norm_map p.2
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        normRead.symm.trans_le bounded
    refine (measure_mono contained).trans_lt ?_
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top _ _)
      (NativePerpendicularBallVolume.volume_closedBall_lt_top omega0 R)

/-- The actual zero-velocity fiber is null when the perpendicular
Lebesgue space has positive dimension. No sphere non-atomicity is used. -/
theorem incidenceMeasure_zero_velocity {d : ℕ} (hd : 2 ≤ d)
    (omega0 : CollisionNormal d) :
    incidenceMeasure omega0 {p : CollisionNormal d × Velocity d | p.2 = 0} = 0 := by
  let K : Submodule ℝ (Velocity d) := (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ
  have exponent : d - 1 ≠ 0 := by omega
  have nativeZero : (volume : Measure K) ({0} : Set K) = 0 := by
    have scaling := NativePerpendicularBallVolume.volume_closedBall_eq_radius_pow_mul_reference_unit
      omega0 omega0 (R := 0) (le_refl 0)
    simpa only [Metric.closedBall_zero, zero_pow exponent, ENNReal.ofReal_zero, zero_mul]
      using scaling
  have preimage :
      (fun p : CollisionNormal d × K =>
        (p.1, (perpendicularReflection omega0 p.1 p.2 : Velocity d))) ⁻¹'
          {p : CollisionNormal d × Velocity d | p.2 = 0} =
        Set.univ ×ˢ ({0} : Set K) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      true_and, Set.mem_singleton_iff]
    have normRead : ‖(perpendicularReflection omega0 p.1 p.2 : Velocity d)‖ =
        ‖p.2‖ := (perpendicularReflection omega0 p.1).norm_map p.2
    constructor
    · intro zero
      apply norm_eq_zero.mp
      rw [← normRead, zero, norm_zero]
    · intro zero
      apply norm_eq_zero.mp
      rw [normRead, zero, norm_zero]
  have measurableZero : MeasurableSet
      {p : CollisionNormal d × Velocity d | p.2 = 0} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  rw [incidenceMeasure, Measure.map_apply (measurable_realization omega0) measurableZero,
    preimage, Measure.prod_prod, nativeZero, mul_zero]

end

end Boltzmann.HardSphere.NativeZeroOffsetLeftMeasure
