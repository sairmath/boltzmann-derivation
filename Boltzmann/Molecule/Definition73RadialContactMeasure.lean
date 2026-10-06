module

public import Boltzmann.Molecule.Definition73LocalVectorDelta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Radial contact measure and the incoming time Jacobian

Exact prerequisites from equations (7.3)--(7.4), paper p.64, for the
strict-incoming branch toward equation (7.15), paper p.67. The radial
constraint is an actual measure on the contact sphere, normalized by the
genuine polar-coordinate identity. On the strict incoming branch of an affine
relative trajectory, the distance map is injective and its exact Jacobian
pushes flux-weighted time volume to radial-distance volume.

The surface-coarea representation and the strict-incoming time-pullback
representation describe the same radial Dirac constraint in alternative
coordinates; their Jacobian factors must not be multiplied together. No Dirac
delta is represented as an ordinary function. The definitions are totalized
for `epsilon ≤ 0`, but the physical hard-sphere interpretation requires
`0 < epsilon`. The regular incoming radial time measure is constructed by an
actual measurable-embedding pullback and inverse Jacobian. It evaluates to one
flux-normalized event, or zero when there is no strict incoming contact.
Grazing/exceptional-set analysis, joint input disintegration, the full
prescribed-dynamics assertion, and equation (7.15) remain open.
-/

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

/-- The radial contact measure: ordinary surface measure at radius epsilon,
with the exact codimension-one scaling, not normalized probability measure. -/
def definition73RadialContactMeasure (d : ℕ) (epsilon : ℝ) : Measure (Velocity d) :=
  ENNReal.ofReal (epsilon ^ (d - 1)) •
    (HardSphere.collisionSphereMeasure d).map
      (fun omega : HardSphere.CollisionNormal d => epsilon • (omega : Velocity d))

/-- The actual sphere parameterization gives the contact test-function formula. -/
theorem lintegral_definition73RadialContactMeasure {d : ℕ} (epsilon : ℝ)
    {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ x, Q x ∂definition73RadialContactMeasure d epsilon =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ omega : HardSphere.CollisionNormal d,
          Q (epsilon • (omega : Velocity d)) ∂HardSphere.collisionSphereMeasure d := by
  rw [definition73RadialContactMeasure, lintegral_smul_measure,
    lintegral_map hQ (by fun_prop)]
  rfl

/-- The measure really is supported on the radius-epsilon contact surface. -/
theorem definition73RadialContactMeasure_compl_sphere {d : ℕ} {epsilon : ℝ}
    (he : 0 < epsilon) :
    definition73RadialContactMeasure d epsilon (Metric.sphere 0 epsilon)ᶜ = 0 := by
  rw [definition73RadialContactMeasure, Measure.smul_apply,
    Measure.map_apply (by fun_prop) (Metric.isClosed_sphere.measurableSet.compl)]
  have hempty :
      (fun omega : HardSphere.CollisionNormal d => epsilon • (omega : Velocity d)) ⁻¹'
        (Metric.sphere 0 epsilon)ᶜ = ∅ := by
    ext omega
    simp [norm_smul, abs_of_pos he]
  rw [hempty, measure_empty, smul_zero]

/-- Its exact finite mass is epsilon^(d-1) times the unit-sphere area. -/
theorem definition73RadialContactMeasure_mass (d : ℕ) (epsilon : ℝ) :
    definition73RadialContactMeasure d epsilon univ =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          (d * volume (Metric.ball (0 : Velocity d) 1)) ∧
      definition73RadialContactMeasure d epsilon univ ≠ ⊤ := by
  have heq : definition73RadialContactMeasure d epsilon univ =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        HardSphere.collisionSphereMeasure d univ := by
    rw [definition73RadialContactMeasure, Measure.smul_apply,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
    rfl
  refine ⟨by rw [heq, HardSphere.collisionSphereMeasure_univ], ?_⟩
  rw [heq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- Genuine polar pushforward with the actual unnormalized collision sphere.
The radial measure `volumeIoiPow (d-1)` contains precisely r^(d-1) dr. -/
theorem measurePreserving_definition73Polar {d : ℕ} (hd : 0 < d) :
    MeasurePreserving
      (fun p : HardSphere.CollisionNormal d × Ioi (0 : ℝ) =>
        p.2.1 • (p.1 : Velocity d))
      ((HardSphere.collisionSphereMeasure d).prod (Measure.volumeIoiPow (d - 1)))
      (volume : Measure (Velocity d)) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let e := homeomorphUnitSphereProd (Velocity d)
  have hp := (volume : Measure (Velocity d)).measurePreserving_homeomorphUnitSphereProd
  have hi := MeasurePreserving.symm e.toMeasurableEquiv hp
  have hc : MeasurePreserving
      (Subtype.val : ({0}ᶜ : Set (Velocity d)) → Velocity d)
      (volume.comap Subtype.val) volume := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe (measurableSet_singleton _).compl]
    simp
  simpa [e, Function.comp_def, HardSphere.collisionSphereMeasure,
    finrank_euclideanSpace_fin] using hc.comp hi

/-- Coarea for the radial contact measures, with no integrability assumption.
This fixes the surface normalization by ambient Lebesgue volume, not by a
formal declaration about a delta function. Positive dimension is explicit. -/
theorem lintegral_eq_lintegral_radialContact {d : ℕ} (hd : 0 < d)
    {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ x, Q x =
      ∫⁻ r : Ioi (0 : ℝ), ∫⁻ x, Q x ∂definition73RadialContactMeasure d r.1
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  rw [← (measurePreserving_definition73Polar hd).lintegral_comp hQ]
  rw [lintegral_prod_symm
    (fun p : HardSphere.CollisionNormal d × Ioi (0 : ℝ) => Q (p.2.1 • (p.1 : Velocity d)))
    (hQ.comp (by fun_prop)).aemeasurable]
  simp_rw [lintegral_definition73RadialContactMeasure _ hQ]
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)]
  · rfl
  · exact (hQ.comp (by fun_prop : Measurable
      (fun p : Ioi (0 : ℝ) × HardSphere.CollisionNormal d =>
        p.1.1 • (p.2 : Velocity d)))).lintegral_prod_right'

/-- The strict incoming branch of the actual affine relative trajectory. It
is allowed to be empty, including for zero relative velocity. -/
def definition73IncomingTimes {d : ℕ} (x u : Velocity d) : Set ℝ :=
  {t | ⟪u, x + t • u⟫_ℝ < 0}

private theorem incoming_nonzero {d : ℕ} {x u : Velocity d} {t : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) : x + t • u ≠ 0 := by
  intro h
  simp [definition73IncomingTimes, h] at ht

private theorem convex_incomingTimes {d : ℕ} (x u : Velocity d) :
    Convex ℝ (definition73IncomingTimes x u) := by
  intro s hs t ht a b ha hb hab
  change ⟪u, x + (a • s + b • t) • u⟫_ℝ < 0
  change ⟪u, x + s • u⟫_ℝ < 0 at hs
  change ⟪u, x + t • u⟫_ℝ < 0 at ht
  simp only [inner_add_right, inner_smul_right, smul_eq_mul] at *
  by_cases hb0 : b = 0
  · subst b
    simp only [add_zero] at hab
    subst a
    simpa using hs
  have hsum := add_lt_add_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos ha hs.le)
    (mul_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm hb0)) ht)
  calc
    ⟪u, x⟫_ℝ + (a * s + b * t) * ⟪u, u⟫_ℝ =
        (a + b) * ⟪u, x⟫_ℝ + (a * s + b * t) * ⟪u, u⟫_ℝ := by rw [hab, one_mul]
    _ = a * (⟪u, x⟫_ℝ + s * ⟪u, u⟫_ℝ) +
        b * (⟪u, x⟫_ℝ + t * ⟪u, u⟫_ℝ) := by ring
    _ < 0 := by simpa using hsum

/-- The true derivative of the distance along affine free flight. -/
theorem hasDerivAt_definition73SeparationNorm {d : ℕ} (x u : Velocity d) {t : ℝ}
    (ht : x + t • u ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖x + s • u‖)
      (⟪u, x + t • u⟫_ℝ / ‖x + t • u‖) t := by
  have ha : HasDerivAt (fun s : ℝ => x + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  have h := ha.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  rw [real_inner_comm]
  field_simp

/-- Strictly incoming separation is strictly decreasing, so a radius has at
most one strictly incoming contact time. No injectivity premise is supplied. -/
theorem strictAntiOn_definition73SeparationNorm {d : ℕ} (x u : Velocity d) :
    StrictAntiOn (fun t : ℝ => ‖x + t • u‖) (definition73IncomingTimes x u) := by
  apply strictAntiOn_of_deriv_neg (convex_incomingTimes x u) (by fun_prop)
  intro t ht
  have hi := interior_subset ht
  rw [(hasDerivAt_definition73SeparationNorm x u (incoming_nonzero hi)).deriv]
  exact div_neg_of_neg_of_pos hi (norm_pos_iff.mpr (incoming_nonzero hi))

/-- The actual incoming radial speed, extended by zero off the incoming
branch. The normal here is r/|r|; at contact it is exactly r/epsilon. -/
def definition73RadialFlux {d : ℕ} (x u : Velocity d) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (-min (⟪u, x + t • u⟫_ℝ / ‖x + t • u‖) 0)

private theorem radialFlux_eq_abs {d : ℕ} {x u : Velocity d} {t : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) :
    definition73RadialFlux x u t =
      ENNReal.ofReal |⟪u, x + t • u⟫_ℝ / ‖x + t • u‖| := by
  have hn : ⟪u, x + t • u⟫_ℝ / ‖x + t • u‖ < 0 :=
    div_neg_of_neg_of_pos ht (norm_pos_iff.mpr (incoming_nonzero ht))
  simp [definition73RadialFlux, min_eq_left hn.le, abs_of_neg hn]

/-- Exact time-to-radius change of variables on any measurable portion of the
strict incoming branch, including its actual restricted Lebesgue measure. -/
theorem map_definition73RadialFlux_timeVolume {d : ℕ} (x u : Velocity d)
    {s : Set ℝ} (hs : MeasurableSet s) (hi : s ⊆ definition73IncomingTimes x u) :
    Measure.map (fun t : ℝ => ‖x + t • u‖)
      ((volume.restrict s).withDensity (definition73RadialFlux x u)) =
      volume.restrict ((fun t : ℝ => ‖x + t • u‖) '' s) := by
  have hderiv := fun (t : ℝ) (ht : t ∈ s) =>
    (hasDerivAt_definition73SeparationNorm x u (incoming_nonzero (hi ht))).hasFDerivAt
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar volume hs.nullMeasurableSet
    (fun t ht => (hderiv t ht).hasFDerivWithinAt)
    ((strictAntiOn_definition73SeparationNorm x u).injOn.mono hi)
  simp only [ContinuousLinearMap.det_toSpanSingleton] at hm
  rw [← hm]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hs] with t ht
  exact radialFlux_eq_abs (hi ht)

/-- Nonnegative test-function version of the same genuine time Jacobian. -/
theorem lintegral_definition73RadialFlux_timeChange {d : ℕ} (x u : Velocity d)
    {s : Set ℝ} (hs : MeasurableSet s) (hi : s ⊆ definition73IncomingTimes x u)
    (Q : ℝ → ℝ≥0∞) :
    ∫⁻ r in (fun t : ℝ => ‖x + t • u‖) '' s, Q r =
      ∫⁻ t in s, definition73RadialFlux x u t * Q ‖x + t • u‖ := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun t ht => (hasDerivAt_definition73SeparationNorm x u
      (incoming_nonzero (hi ht))).hasDerivWithinAt)
    ((strictAntiOn_definition73SeparationNorm x u).injOn.mono hi)]
  exact setLIntegral_congr_fun hs fun t ht => by rw [radialFlux_eq_abs (hi ht)]

/-- On the actual positive-radius contact surface, the radial Jacobian is
exactly the printed incoming negative-part flux in C453. -/
theorem definition73RadialFlux_eq_incomingFlux_at_contact {d : ℕ}
    (p : ℝ × (PhasePoint d × PhasePoint d)) {epsilon : ℝ}
    (hcontact : ‖p.2.1.1 - p.2.2.1 + p.1 • (p.2.1.2 - p.2.2.2)‖ = epsilon) :
    definition73RadialFlux (p.2.1.1 - p.2.2.1) (p.2.1.2 - p.2.2.2) p.1 =
      definition73IncomingFlux epsilon p := by
  simp only [definition73RadialFlux, definition73IncomingFlux,
    HardSphere.collisionCoefficient, definition73ContactNormal, inner_smul_right, hcontact]
  rw [div_eq_mul_inv, mul_comm _ epsilon⁻¹]

/-- The incoming radial coordinate is a genuine measurable embedding. Thus
the measure comap below uses its actual injective branch, not a totalized
non-injective comap (which Lean would otherwise define to be zero). -/
theorem measurableEmbedding_definition73IncomingRadius {d : ℕ} (x u : Velocity d) :
    MeasurableEmbedding
      ((definition73IncomingTimes x u).domRestrict (fun t : ℝ => ‖x + t • u‖)) := by
  apply ContinuousOn.measurableEmbedding
    ((isOpen_lt (by fun_prop : Continuous (fun t : ℝ => ⟪u, x + t • u⟫_ℝ))
      continuous_const).measurableSet)
    (by fun_prop)
    (strictAntiOn_definition73SeparationNorm x u).injOn

private theorem radialFlux_pos_ne_top {d : ℕ} {x u : Velocity d} {t : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) :
    0 < definition73RadialFlux x u t ∧ definition73RadialFlux x u t ≠ ⊤ := by
  have hn := div_neg_of_neg_of_pos ht (norm_pos_iff.mpr (incoming_nonzero ht))
  simp only [definition73RadialFlux, min_eq_left hn.le]
  exact ⟨ENNReal.ofReal_pos.mpr (neg_pos.mpr hn), ENNReal.ofReal_ne_top⟩

/-- Pull back the radius Dirac along the actual strict incoming radial
coordinate, divide by its genuine nonzero Jacobian, and include the time
subtype into the real line. This is a singular measure, not a delta function.
Its choice of inverse Jacobian is fixed by `map_definition73RadialFlux_timeVolume`. -/
def definition73RadialTimeMeasure {d : ℕ} (x u : Velocity d) (epsilon : ℝ) : Measure ℝ :=
  Measure.map (Subtype.val : definition73IncomingTimes x u → ℝ)
    (((Measure.dirac epsilon).comap
      ((definition73IncomingTimes x u).domRestrict (fun t : ℝ => ‖x + t • u‖))).withDensity
        (fun t : definition73IncomingTimes x u => (definition73RadialFlux x u t.1)⁻¹))

private theorem incomingRadius_comap_dirac {d : ℕ} {x u : Velocity d} {t epsilon : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) (hc : ‖x + t • u‖ = epsilon) :
    (Measure.dirac epsilon).comap
      ((definition73IncomingTimes x u).domRestrict (fun s : ℝ => ‖x + s • u‖)) =
        Measure.dirac (⟨t, ht⟩ : definition73IncomingTimes x u) := by
  have he := measurableEmbedding_definition73IncomingRadius x u
  have hm : Measure.map
      ((definition73IncomingTimes x u).domRestrict (fun s : ℝ => ‖x + s • u‖))
      (Measure.dirac (⟨t, ht⟩ : definition73IncomingTimes x u)) = Measure.dirac epsilon := by
    rw [Measure.map_dirac' he.measurable]
    exact congrArg Measure.dirac hc
  rw [← hm, he.comap_map]

/-- At an actual strict incoming contact, the unweighted radial time mass is
the reciprocal Jacobian. No chosen collision time or desired measure identity
is part of the definition; uniqueness follows from the actual radial map. -/
theorem definition73RadialTimeMeasure_eq_invFlux_dirac {d : ℕ}
    {x u : Velocity d} {t epsilon : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) (hc : ‖x + t • u‖ = epsilon) :
    definition73RadialTimeMeasure x u epsilon =
      (definition73RadialFlux x u t)⁻¹ • Measure.dirac t := by
  rw [definition73RadialTimeMeasure, incomingRadius_comap_dirac ht hc,
    dirac_withDensity, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    Measure.map_dirac' measurable_subtype_coe]

/-- With no strict incoming contact the actual pullback measure vanishes.
This includes zero relative velocity and radii attained only at grazing. -/
theorem definition73RadialTimeMeasure_eq_zero {d : ℕ} (x u : Velocity d) (epsilon : ℝ)
    (hn : ¬∃ t ∈ definition73IncomingTimes x u, ‖x + t • u‖ = epsilon) :
    definition73RadialTimeMeasure x u epsilon = 0 := by
  have he := measurableEmbedding_definition73IncomingRadius x u
  have hnot : epsilon ∉ Set.range
      ((definition73IncomingTimes x u).domRestrict (fun t : ℝ => ‖x + t • u‖)) := by
    rintro ⟨t, ht⟩
    exact hn ⟨t.1, t.2, ht⟩
  have hz : (Measure.dirac epsilon).comap
      ((definition73IncomingTimes x u).domRestrict (fun t : ℝ => ‖x + t • u‖)) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [he.comap_apply, Set.image_univ]
    exact dirac_eq_zero_iff_not_mem he.measurableSet_range |>.mpr hnot
  simp [definition73RadialTimeMeasure, hz]

/-- The genuine incoming flux cancels the reciprocal radial Jacobian exactly
as measures, yielding unit mass at the unique regular contact time. -/
theorem definition73RadialTimeMeasure_withFlux {d : ℕ}
    {x u : Velocity d} {t epsilon : ℝ}
    (ht : t ∈ definition73IncomingTimes x u) (hc : ‖x + t • u‖ = epsilon) :
    (definition73RadialTimeMeasure x u epsilon).withDensity (definition73RadialFlux x u) =
      Measure.dirac t := by
  rw [definition73RadialTimeMeasure_eq_invFlux_dirac ht hc,
    withDensity_smul_measure, dirac_withDensity, smul_smul,
    ENNReal.inv_mul_cancel (radialFlux_pos_ne_top ht).1.ne' (radialFlux_pos_ne_top ht).2,
    one_smul]


end

end Boltzmann.Molecule
