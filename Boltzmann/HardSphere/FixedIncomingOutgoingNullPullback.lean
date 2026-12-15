module

public import Boltzmann.HardSphere.Collision
public import Boltzmann.HardSphere.UnitNormalCoordinateNullPullback

/-!
# Fixed-incoming first-outgoing null-set pullback

Source context: the actual hard-sphere map in (1.14) and complete locked
Appendix A, printed pages 188--189. The incoming velocity is fixed before
integration. This file uses genuine polar coordinates and a one-dimensional
linear-coordinate pullback, not a restriction of velocity-pair measure
preservation to a fiber. The sphere measure is the full unnormalized measure.

Positive polar radii first use the exact Haar-to-sphere measure identity.
Its strictly positive radial density is removed, while translated subtraction
and real negation handle negative radii. Radius zero is genuinely Lebesgue-null.
The scalar coordinate map then yields the first outgoing velocity. Reversing
Fubini is done only for measurable null sets; the packaged null-set result
subsequently handles arbitrary AE predicates. Every dimension is allowed,
including the empty collision sphere in dimension zero. No density bound,
phase regularity, norm estimate, or Appendix-A conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

private theorem ae_positive_radial_of_ae {P : Boltzmann.Velocity d → Prop}
    (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), P (r • (ω : Boltzmann.Velocity d)) := by
  have hn : ∀ᵐ x : ({0}ᶜ : Set (Boltzmann.Velocity d))
      ∂(volume : Measure (Boltzmann.Velocity d)).comap Subtype.val, P x.1 :=
    (ae_restrict_iff_subtype (measurableSet_singleton _).compl).mp (ae_restrict_of_ae hP)
  let e := (homeomorphUnitSphereProd (Boltzmann.Velocity d)).toMeasurableEquiv
  have he : MeasurePreserving e
      ((volume : Measure (Boltzmann.Velocity d)).comap Subtype.val)
      ((collisionSphereMeasure d).prod
        (Measure.volumeIoiPow (Module.finrank ℝ (Boltzmann.Velocity d) - 1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd _
  have hp := he.symm.quasiMeasurePreserving.ae hn
  have hp' : ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
      ∀ᵐ r : Ioi (0 : ℝ) ∂Measure.volumeIoiPow
        (Module.finrank ℝ (Boltzmann.Velocity d) - 1),
        P (r.1 • (ω : Boltzmann.Velocity d)) := by
    simpa only [e, Homeomorph.toMeasurableEquiv_symm_coe,
      homeomorphUnitSphereProd_symm_apply_coe] using
      Measure.ae_ae_of_ae_prod hp
  filter_upwards [hp'] with ω hω
  apply (ae_restrict_iff_subtype measurableSet_Ioi).mpr
  rw [Measure.volumeIoiPow, ae_withDensity_iff (by fun_prop)] at hω
  filter_upwards [hω] with r hr
  exact hr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos r.2 _))

/-- A volume-almost-everywhere velocity predicate holds on almost every
oriented radial line through every fixed center, at almost every real radius.
The zero radius is removed by its genuine one-dimensional nullity. -/
theorem ae_ae_add_smul_unitNormal_of_ae (v : Boltzmann.Velocity d)
    {P : Boltzmann.Velocity d → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
      ∀ᵐ r : ℝ ∂volume, P (v + r • (ω : Boltzmann.Velocity d)) := by
  have hplus : ∀ᵐ x : Boltzmann.Velocity d ∂volume, P (v + x) :=
    (measurePreserving_add_left volume v).quasiMeasurePreserving.ae hP
  have hminus : ∀ᵐ x : Boltzmann.Velocity d ∂volume, P (v - x) :=
    (volume.measurePreserving_sub_left v).quasiMeasurePreserving.ae hP
  filter_upwards [ae_positive_radial_of_ae hplus, ae_positive_radial_of_ae hminus]
    with ω hωplus hωminus
  have hpos : ∀ᵐ r : ℝ ∂volume, 0 < r → P (v + r • (ω : Boltzmann.Velocity d)) :=
    (ae_restrict_iff' measurableSet_Ioi).mp hωplus
  have hnegaux : ∀ᵐ r : ℝ ∂volume, 0 < r → P (v - r • (ω : Boltzmann.Velocity d)) :=
    (ae_restrict_iff' measurableSet_Ioi).mp hωminus
  have hneg := (volume.measurePreserving_neg (G := ℝ)).quasiMeasurePreserving.ae hnegaux
  filter_upwards [hpos, hneg, (volume : Measure ℝ).ae_ne 0] with r hp hn hr
  rcases lt_or_gt_of_ne hr with hr | hr
  · simpa only [neg_smul, sub_neg_eq_add] using hn (neg_pos.mpr hr)
  · exact hp hr

private theorem postVelocity_eq_add_inner_sub_smul
    (v v₁ ω : Boltzmann.Velocity d) :
    postVelocity v v₁ ω = v + inner ℝ (v₁ - v) ω • ω := by
  rw [postVelocity, collisionCoefficient, ← neg_sub v₁ v, inner_neg_left,
    neg_smul, sub_neg_eq_add]

/-- For every fixed incoming velocity, the first outgoing velocity map
pulls back ambient null sets under partner volume times the full sphere measure.
No velocity-pair result is restricted to a fixed incoming fiber. -/
theorem quasiMeasurePreserving_postVelocity_fixedIncoming (v : Boltzmann.Velocity d) :
    MeasureTheory.QuasiMeasurePreserving
      (fun p : Boltzmann.Velocity d × CollisionNormal d => postVelocity v p.1 p.2)
      ((volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d))
      volume := by
  have hm : Measurable
      (fun p : Boltzmann.Velocity d × CollisionNormal d => postVelocity v p.1 p.2) := by
    unfold postVelocity collisionCoefficient
    fun_prop
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
  rw [Measure.map_apply hm hs]
  have hsAE : ∀ᵐ u : Boltzmann.Velocity d ∂volume, u ∉ s := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  have hpolar := ae_ae_add_smul_unitNormal_of_ae v hsAE
  have hnormal : ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume, postVelocity v v₁ ω ∉ s := by
    filter_upwards [hpolar] with ω hω
    simpa only [postVelocity_eq_add_inner_sub_smul] using
      Boltzmann.Kinetic.ae_inner_sub_unitNormal_of_ae v ω hω
  have hmeas : MeasurableSet
      {p : Boltzmann.Velocity d × CollisionNormal d | postVelocity v p.1 p.2 ∉ s} :=
    (hs.preimage hm).compl
  have horder : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, postVelocity v v₁ ω ∉ s :=
    (Measure.ae_ae_comm hmeas).mpr hnormal
  have hprod := (Measure.ae_prod_iff_ae_ae hmeas).mpr horder
  change (volume.prod (collisionSphereMeasure d))
    {p : Boltzmann.Velocity d × CollisionNormal d | postVelocity v p.1 p.2 ∈ s} = 0
  simpa only [ae_iff, not_not] using hprod

/-- Every ambient velocity-AE predicate pulls back at each fixed incoming
velocity, in the actual partner-then-normal collision integration order. -/
theorem ae_ae_postVelocity_fixedIncoming_of_ae (v : Boltzmann.Velocity d)
    {P : Boltzmann.Velocity d → Prop} (hP : ∀ᵐ u ∂volume, P u) :
    ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, P (postVelocity v v₁ ω) :=
  Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_postVelocity_fixedIncoming v).ae hP)

end

end Boltzmann.HardSphere
