module

public import Boltzmann.HardSphere.FixedIncomingPartnerNullPullback
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Fixed-incoming second-outgoing null-set pullback in source dimensions

Source: the actual collision geometry in (1.14) and complete Appendix A,
printed pages 188--189 of locked arXiv:2408.07818v3, with the dimension
restriction from Theorem 1 on printed pages 5--7. The incoming velocity is
fixed before both collision integrations, and the sphere measure is the
full unnormalized measure. Differential surjectivity is not used as a
substitute for a measure proof.

The map is differentiable away from the orthogonal hyperplane and is its
own inverse away from that hyperplane and the line spanned by the fixed
relative velocity. In dimension at least two these exceptional subspaces
are genuinely null. The ambient null pullback follows from the actual
differentiable-image nullity theorem. Exact polar coordinates transfer a
sphere-AE predicate to normalized ambient vectors. The ambient rational
null pullback and positive homogeneity then return it to sphere-AE by
choosing a genuinely good radius in a positive-measure interval.

The exact complementary-projection identity turns the first outgoing
velocity at the transformed normal into the second outgoing velocity at
the original normal. The already proved first-outgoing null pullback and
measurable-null-set Fubini therefore yield the actual second-outgoing null
pullback for every dimension at least two. The exceptional zero relative
velocity is genuinely volume-null. The dimension restriction is essential:
in dimension one the second outgoing velocity is the fixed incoming one.
No velocity-pair AE event is restricted to a fixed incoming fiber. No
density bound, representative regularity, spatial cover, norm estimate,
or Appendix-A collision estimate is inferred from this geometric theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-- Homogeneous rational normal change associated with a fixed relative
velocity. Its total definition uses the ordinary real division convention. -/
def secondOutgoingNormalInvolution (u w : Boltzmann.Velocity d) : Boltzmann.Velocity d :=
  (‖w‖ ^ 2 / inner ℝ u w) • u - w

private theorem normalInvolution_norm_sq (u w : Boltzmann.Velocity d)
    (hinner : inner ℝ u w ≠ 0) :
    ‖secondOutgoingNormalInvolution u w‖ ^ 2 =
      (‖w‖ ^ 2 / inner ℝ u w) * inner ℝ u (secondOutgoingNormalInvolution u w) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [secondOutgoingNormalInvolution, inner_sub_left, inner_sub_right,
    real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm w u]
  have hwu : inner ℝ w u ≠ 0 := by rwa [real_inner_comm]
  field_simp [hinner, hwu]
  ring

private theorem normalInvolution_ne_zero (u w : Boltzmann.Velocity d)
    (hline : w ∉ Submodule.span ℝ {u}) : secondOutgoingNormalInvolution u w ≠ 0 := by
  intro hzero
  have hw : w = (‖w‖ ^ 2 / inner ℝ u w) • u := (sub_eq_zero.mp hzero).symm
  rw [hw] at hline
  exact hline (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))

private theorem normalInvolution_inner_ne_zero (u w : Boltzmann.Velocity d)
    (hinner : inner ℝ u w ≠ 0) (hline : w ∉ Submodule.span ℝ {u}) :
    inner ℝ u (secondOutgoingNormalInvolution u w) ≠ 0 := by
  intro hzero
  have hnorm := normalInvolution_norm_sq u w hinner
  rw [hzero, mul_zero] at hnorm
  exact normalInvolution_ne_zero u w hline (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- The actual ambient normal change is its own inverse on the full
nondegenerate domain, with no inverse-map or rank premise. -/
theorem secondOutgoingNormalInvolution_involutive_at
    (u w : Boltzmann.Velocity d) (hinner : inner ℝ u w ≠ 0)
    (hline : w ∉ Submodule.span ℝ {u}) :
    secondOutgoingNormalInvolution u (secondOutgoingNormalInvolution u w) = w := by
  have hi := normalInvolution_inner_ne_zero u w hinner hline
  rw [secondOutgoingNormalInvolution, normalInvolution_norm_sq u w hinner,
    mul_div_cancel_right₀ _ hi]
  simp only [secondOutgoingNormalInvolution, sub_sub_cancel]

private theorem differentiableAt_normalInvolution (u w : Boltzmann.Velocity d)
    (hinner : inner ℝ u w ≠ 0) :
    DifferentiableAt ℝ (secondOutgoingNormalInvolution u) w := by
  change DifferentiableAt ℝ
    (fun x : Boltzmann.Velocity d => (‖x‖ ^ 2 / inner ℝ u x) • u - x) w
  have hid : DifferentiableAt ℝ (fun x : Boltzmann.Velocity d => x) w := differentiableAt_id
  have hnorm : DifferentiableAt ℝ (fun x : Boltzmann.Velocity d => ‖x‖ ^ 2) w := hid.norm_sq ℝ
  have hden : DifferentiableAt ℝ (fun x : Boltzmann.Velocity d => inner ℝ u x) w :=
    (differentiableAt_const u).inner ℝ hid
  have hratio := hnorm.mul (hden.inv hinner)
  convert! (hratio.smul (differentiableAt_const u)).sub hid using 1

private theorem ae_normalInvolution_good {d : ℕ} (hd : 2 ≤ d)
    (u : Boltzmann.Velocity d) (hu : u ≠ 0) :
    ∀ᵐ w : Boltzmann.Velocity d ∂volume,
      inner ℝ u w ≠ 0 ∧ w ∉ Submodule.span ℝ {u} := by
  have hline : Submodule.span ℝ {u} ≠ ⊤ := by
    intro htop
    have hr := finrank_span_singleton (K := ℝ) hu
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hr
    omega
  have horth : (Submodule.span ℝ {u})ᗮ ≠ ⊤ := by
    intro htop
    have hm : u ∈ (Submodule.span ℝ {u})ᗮ := htop.symm ▸ Submodule.mem_top
    have hz := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hm
    exact hu (inner_self_eq_zero.mp hz)
  have hlineNull := Measure.addHaar_submodule
    (volume : Measure (Boltzmann.Velocity d)) _ hline
  have horthNull := Measure.addHaar_submodule
    (volume : Measure (Boltzmann.Velocity d)) _ horth
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hlineNull,
    measure_eq_zero_iff_ae_notMem.mp horthNull] with w hwline hworth
  refine ⟨?_, hwline⟩
  intro hz
  apply hworth
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz

/-- The rational normal involution genuinely pulls back ambient null sets
in every dimension at least two. The proof uses its explicit inverse and
differentiable-image nullity, not an unproved submersion principle. -/
theorem quasiMeasurePreserving_secondOutgoingNormalInvolution
    (hd : 2 ≤ d) (u : Boltzmann.Velocity d) (hu : u ≠ 0) :
    MeasureTheory.QuasiMeasurePreserving (secondOutgoingNormalInvolution u)
      (volume : Measure (Boltzmann.Velocity d)) volume := by
  have hm : Measurable (secondOutgoingNormalInvolution u) := by
    unfold secondOutgoingNormalInvolution
    fun_prop
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
  rw [Measure.map_apply hm hs]
  let good : Set (Boltzmann.Velocity d) :=
    {w | inner ℝ u w ≠ 0 ∧ w ∉ Submodule.span ℝ {u}}
  have himage : volume (secondOutgoingNormalInvolution u '' (s ∩ good)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (volume : Measure (Boltzmann.Velocity d))
      (fun w hw => (differentiableAt_normalInvolution u w hw.2.1).differentiableWithinAt)
      (measure_mono_null inter_subset_left hnull)
  have havoid := measure_eq_zero_iff_ae_notMem.mp himage
  have hgood := ae_normalInvolution_good hd u hu
  have hae : ∀ᵐ w : Boltzmann.Velocity d ∂volume,
      secondOutgoingNormalInvolution u w ∉ s := by
    filter_upwards [hgood, havoid] with w hw hnot
    intro hmem
    apply hnot
    refine ⟨secondOutgoingNormalInvolution u w, ⟨hmem, ?_⟩,
      secondOutgoingNormalInvolution_involutive_at u w hw.1 hw.2⟩
    refine ⟨normalInvolution_inner_ne_zero u w hw.1 hw.2, ?_⟩
    intro hline
    have hFline : secondOutgoingNormalInvolution u
        (secondOutgoingNormalInvolution u w) ∈ Submodule.span ℝ {u} :=
      Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)) hline
    rw [secondOutgoingNormalInvolution_involutive_at u w hw.1 hw.2] at hFline
    exact hw.2 hFline
  change volume {w : Boltzmann.Velocity d | secondOutgoingNormalInvolution u w ∈ s} = 0
  simpa only [ae_iff, not_not] using hae

private theorem normalInvolution_pos_smul (u w : Boltzmann.Velocity d)
    {r : ℝ} (hr : 0 < r) :
    secondOutgoingNormalInvolution u (r • w) = r • secondOutgoingNormalInvolution u w := by
  have hratio : (r * ‖w‖) ^ 2 / (r * inner ℝ u w) =
      r * (‖w‖ ^ 2 / inner ℝ u w) := by
    by_cases hi : inner ℝ u w = 0
    · simp [hi]
    · field_simp
  simp only [secondOutgoingNormalInvolution, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    inner_smul_right, hratio, mul_smul, smul_sub]

private theorem normalize_pos_smul (w : Boltzmann.Velocity d) {r : ℝ} (hr : 0 < r) :
    ‖r • w‖⁻¹ • (r • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

private theorem ae_normalize_of_collisionSphere_ae (u : Boltzmann.Velocity d)
    (hu : u ≠ 0) {P : Boltzmann.Velocity d → Prop}
    (hP : ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, P (ω : Boltzmann.Velocity d)) :
    ∀ᵐ w : Boltzmann.Velocity d ∂volume, P (‖w‖⁻¹ • w) := by
  letI : Nontrivial (Boltzmann.Velocity d) := ⟨⟨u, 0, hu⟩⟩
  have hp := (Measure.quasiMeasurePreserving_fst
    (μ := collisionSphereMeasure d)
    (ν := Measure.volumeIoiPow (Module.finrank ℝ (Boltzmann.Velocity d) - 1))).ae hP
  have he : MeasurePreserving (homeomorphUnitSphereProd (Boltzmann.Velocity d))
      ((volume : Measure (Boltzmann.Velocity d)).comap Subtype.val)
      ((collisionSphereMeasure d).prod
        (Measure.volumeIoiPow (Module.finrank ℝ (Boltzmann.Velocity d) - 1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd _
  have hsub : ∀ᵐ w : ({0}ᶜ : Set (Boltzmann.Velocity d))
      ∂(volume : Measure (Boltzmann.Velocity d)).comap Subtype.val,
        P (‖w.1‖⁻¹ • w.1) := by
    simpa only [homeomorphUnitSphereProd_apply_fst_coe] using he.quasiMeasurePreserving.ae hp
  have hrestricted : ∀ᵐ w : Boltzmann.Velocity d
      ∂(volume : Measure (Boltzmann.Velocity d)).restrict ({0}ᶜ : Set (Boltzmann.Velocity d)),
      P (‖w‖⁻¹ • w) :=
    (ae_restrict_iff_subtype (measurableSet_singleton (0 : Boltzmann.Velocity d)).compl).mpr hsub
  have hfull := (ae_restrict_iff' (measurableSet_singleton _).compl).mp hrestricted
  filter_upwards [hfull, (volume : Measure (Boltzmann.Velocity d)).ae_ne 0] with w hw hwzero
  exact hw hwzero

private theorem ae_collisionSphere_of_ae_radial
    {P : Boltzmann.Velocity d → Prop} {Q : CollisionNormal d → Prop}
    (hP : ∀ᵐ w : Boltzmann.Velocity d ∂volume, P w)
    (hradial : ∀ ω : CollisionNormal d, ∀ r : ℝ, 0 < r →
      P (r • (ω : Boltzmann.Velocity d)) → Q ω) :
    ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, Q ω := by
  have h := ae_ae_add_smul_unitNormal_of_ae (0 : Boltzmann.Velocity d) hP
  filter_upwards [h] with ω hω
  obtain ⟨r, hr, hpr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show (volume : Measure ℝ) (Set.Ioo 0 1) ≠ 0 by norm_num)
    (ae_restrict_of_ae hω)
  exact hradial ω r hr.1 (by simpa only [zero_add] using hpr)

private theorem ae_normalized_normalInvolution_of_collisionSphere_ae
    (hd : 2 ≤ d) (u : Boltzmann.Velocity d) (hu : u ≠ 0)
    {P : Boltzmann.Velocity d → Prop}
    (hP : ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, P (ω : Boltzmann.Velocity d)) :
    ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
      P (‖secondOutgoingNormalInvolution u ω‖⁻¹ • secondOutgoingNormalInvolution u ω) := by
  have hambient := (quasiMeasurePreserving_secondOutgoingNormalInvolution hd u hu).ae
    (ae_normalize_of_collisionSphere_ae u hu hP)
  apply ae_collisionSphere_of_ae_radial hambient
  intro ω r hr h
  simpa only [normalInvolution_pos_smul u ω hr, normalize_pos_smul _ hr] using h

private theorem ae_collisionSphere_normalInvolution_good
    (hd : 2 ≤ d) (u : Boltzmann.Velocity d) (hu : u ≠ 0) :
    ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
      inner ℝ u (ω : Boltzmann.Velocity d) ≠ 0 ∧
        (ω : Boltzmann.Velocity d) ∉ Submodule.span ℝ {u} := by
  apply ae_collisionSphere_of_ae_radial (ae_normalInvolution_good hd u hu)
  intro ω r hr h
  constructor
  · intro hi
    exact h.1 (by rw [inner_smul_right, hi, mul_zero])
  · intro hline
    exact h.2 (Submodule.smul_mem _ r hline)

private theorem postVelocity_normalized_normalInvolution_eq_postPartner
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d)
    (hinner : inner ℝ (v₁ - v) (ω : Boltzmann.Velocity d) ≠ 0)
    (hline : (ω : Boltzmann.Velocity d) ∉ Submodule.span ℝ {v₁ - v}) :
    postVelocity v v₁
      (‖secondOutgoingNormalInvolution (v₁ - v) ω‖⁻¹ •
        secondOutgoingNormalInvolution (v₁ - v) ω) = postPartnerVelocity v v₁ ω := by
  let q := secondOutgoingNormalInvolution (v₁ - v) ω
  have hq : q ≠ 0 := normalInvolution_ne_zero _ _ hline
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have he := normalInvolution_norm_sq (v₁ - v) ω hinner
  change ‖q‖ ^ 2 = (‖(ω : Boltzmann.Velocity d)‖ ^ 2 /
    inner ℝ (v₁ - v) (ω : Boltzmann.Velocity d)) * inner ℝ (v₁ - v) q at he
  rw [CollisionNormal.norm_coe, one_pow] at he
  have hi : inner ℝ (v₁ - v) q =
      inner ℝ (v₁ - v) (ω : Boltzmann.Velocity d) * ‖q‖ ^ 2 := by
    field_simp [hinner] at he
    nlinarith [he]
  have hscalar : (‖q‖⁻¹ * inner ℝ (v₁ - v) q) * ‖q‖⁻¹ =
      inner ℝ (v₁ - v) (ω : Boltzmann.Velocity d) := by
    rw [hi]
    field_simp [hn]
  have hprojection : inner ℝ (v₁ - v) (‖q‖⁻¹ • q) • (‖q‖⁻¹ • q) =
      (v₁ - v) - inner ℝ (v₁ - v) (ω : Boltzmann.Velocity d) • (ω : Boltzmann.Velocity d) := by
    rw [inner_smul_right, smul_smul, hscalar]
    dsimp [q, secondOutgoingNormalInvolution]
    rw [CollisionNormal.norm_coe, one_pow, smul_sub, smul_smul,
      mul_one_div_cancel hinner, one_smul]
  change postVelocity v v₁ (‖q‖⁻¹ • q) = postPartnerVelocity v v₁ ω
  rw [postVelocity, collisionCoefficient, ← neg_sub v₁ v, inner_neg_left,
    neg_smul, sub_neg_eq_add, hprojection]
  rw [postPartnerVelocity, collisionCoefficient, ← neg_sub v₁ v, inner_neg_left, neg_smul]
  abel

private theorem ae_ae_postPartner_of_ae_internal (hd : 2 ≤ d)
    (v : Boltzmann.Velocity d) {P : Boltzmann.Velocity d → Prop}
    (hP : ∀ᵐ u : Boltzmann.Velocity d ∂volume, P u) :
    ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, P (postPartnerVelocity v v₁ ω) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  filter_upwards [ae_ae_postVelocity_fixedIncoming_of_ae v hP,
    (volume : Measure (Boltzmann.Velocity d)).ae_ne v] with v₁ hfirst hv₁
  have hu : v₁ - v ≠ 0 := sub_ne_zero.mpr hv₁
  have htransport := ae_normalized_normalInvolution_of_collisionSphere_ae
    hd (v₁ - v) hu (P := fun η => P (postVelocity v v₁ η)) hfirst
  filter_upwards [htransport, ae_collisionSphere_normalInvolution_good hd (v₁ - v) hu]
    with ω hω hgood
  rwa [postVelocity_normalized_normalInvolution_eq_postPartner v v₁ ω hgood.1 hgood.2] at hω

/-- In every source dimension at least two, the second outgoing velocity
pulls back ambient null sets for each fixed incoming velocity, under partner
volume times the full unnormalized collision sphere measure. -/
theorem quasiMeasurePreserving_postPartnerVelocity_fixedIncoming
    (hd : 2 ≤ d) (v : Boltzmann.Velocity d) :
    MeasureTheory.QuasiMeasurePreserving
      (fun p : Boltzmann.Velocity d × CollisionNormal d => postPartnerVelocity v p.1 p.2)
      ((volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d))
      volume := by
  have hm : Measurable
      (fun p : Boltzmann.Velocity d × CollisionNormal d => postPartnerVelocity v p.1 p.2) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_⟩
  rw [Measure.map_apply hm hs]
  have hsAE : ∀ᵐ u : Boltzmann.Velocity d ∂volume, u ∉ s := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnull
  have horder := ae_ae_postPartner_of_ae_internal hd v hsAE
  have hmeas : MeasurableSet
      {p : Boltzmann.Velocity d × CollisionNormal d | postPartnerVelocity v p.1 p.2 ∉ s} :=
    (hs.preimage hm).compl
  have hprod := (Measure.ae_prod_iff_ae_ae hmeas).mpr horder
  change (volume.prod (collisionSphereMeasure d))
    {p : Boltzmann.Velocity d × CollisionNormal d | postPartnerVelocity v p.1 p.2 ∈ s} = 0
  simpa only [ae_iff, not_not] using hprod

/-- An arbitrary ambient velocity-AE predicate transfers to the actual
second outgoing velocity in the partner-then-normal integration order,
with the incoming velocity fixed before both almost-everywhere quantifiers. -/
theorem ae_ae_postPartnerVelocity_fixedIncoming_of_ae (hd : 2 ≤ d)
    (v : Boltzmann.Velocity d) {P : Boltzmann.Velocity d → Prop}
    (hP : ∀ᵐ u : Boltzmann.Velocity d ∂volume, P u) :
    ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d, P (postPartnerVelocity v v₁ ω) :=
  Measure.ae_ae_of_ae_prod
    ((quasiMeasurePreserving_postPartnerVelocity_fixedIncoming hd v).ae hP)

end

end Boltzmann.HardSphere
