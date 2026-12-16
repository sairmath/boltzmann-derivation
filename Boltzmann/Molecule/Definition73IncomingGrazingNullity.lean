module

public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Boltzmann.HardSphere.CollisionMeasure
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Ordinary input nullity of affine grazing contact

Locked source: arXiv:2408.07818v3, Definition 3.7(2)--(3),
Definition 7.3 and Remark 7.4(1), printed pages 27 and 64--65.
The original virtual incoming positions give the actual relative position
`x + time • u` at every REAL time. A radius contact with zero normal
velocity forces the literal quadratic discriminant to vanish.

For fixed nonzero relative velocity, every positive radial ray meets this
discriminant zero locus in at most one radius. The existing genuine polar
pushforward, weighted radial singleton nullity and product sections prove
ordinary relative-position nullity. No polynomial-nullity axiom or
uncountable union of time-indexed null sets is used.

The exact original phase-pair reordering and ordinary product sections
then prove the literal existential grazing event null. Zero relative
velocity is INCLUDED: the discriminant majorant contains that entire
velocity diagonal, and its ordinary product-volume nullity is proved
explicitly. No stationary trajectory is removed by a hypothesis.

This is an ordinary INPUT phase-volume statement, not a pullback through
a singular contact fiber, an assertion about physical histories, a
prescribed-flow theorem or the identification of the full paper Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

noncomputable section

private def grazingDiscriminant {d : ℕ} (epsilon : ℝ) (x u : Velocity d) : ℝ :=
  ⟪x, u⟫_ℝ ^ 2 - (‖x‖ ^ 2 - epsilon ^ 2) * ‖u‖ ^ 2

/-- Any literal affine grazing contact, at an arbitrary real time, lies
in the original discriminant zero locus. No positivity is needed here. -/
theorem definition73AffineContactDiscriminant_eq_zero_of_grazing
    {d : ℕ} (epsilon : ℝ) (x u : Velocity d) (time : ℝ)
    (radius : ‖x + time • u‖ = epsilon)
    (tangent : ⟪x + time • u, u⟫_ℝ = 0) :
    ⟪x, u⟫_ℝ ^ 2 - (‖x‖ ^ 2 - epsilon ^ 2) * ‖u‖ ^ 2 = 0 := by
  change grazingDiscriminant epsilon x u = 0
  calc
    _ = grazingDiscriminant epsilon (x + time • u) u := by
      simp only [grazingDiscriminant, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_add_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ = 0 := by simp [grazingDiscriminant, tangent, radius]

/-- For a fixed NONZERO relative velocity, the actual discriminant zero
locus is null in ordinary relative-position volume, by genuine polar sections. -/
theorem volume_definition73AffineContactDiscriminant_zero
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (u : Velocity d) (hu : u ≠ 0) :
    (volume : Measure (Velocity d))
      {x | ⟪x, u⟫_ℝ ^ 2 - (‖x‖ ^ 2 - epsilon ^ 2) * ‖u‖ ^ 2 = 0} = 0 := by
  let locus : Set (Velocity d) := {x | grazingDiscriminant epsilon x u = 0}
  have locusMeasurable : MeasurableSet locus := by
    exact measurableSet_eq_fun (by unfold grazingDiscriminant; fun_prop) measurable_const
  let polar : HardSphere.CollisionNormal d × Ioi (0 : ℝ) → Velocity d :=
    fun pair ↦ pair.2.1 • (pair.1 : Velocity d)
  have polarPreserving : MeasurePreserving polar
      ((HardSphere.collisionSphereMeasure d).prod (Measure.volumeIoiPow (d - 1)))
      (volume : Measure (Velocity d)) := measurePreserving_definition73Polar hd
  have radialNull (omega : HardSphere.CollisionNormal d) :
      Measure.volumeIoiPow (d - 1) (Prod.mk omega ⁻¹' (polar ⁻¹' locus)) = 0 := by
    let radialSet : Set (Ioi (0 : ℝ)) := Prod.mk omega ⁻¹' (polar ⁻¹' locus)
    have radialMeasurable : MeasurableSet radialSet :=
      (locusMeasurable.preimage polarPreserving.measurable).preimage measurable_prodMk_left
    have ray (r : Ioi (0 : ℝ)) :
        grazingDiscriminant epsilon (r.1 • (omega : Velocity d)) u =
          r.1 ^ 2 * (⟪(omega : Velocity d), u⟫_ℝ ^ 2 - ‖u‖ ^ 2) +
            epsilon ^ 2 * ‖u‖ ^ 2 := by
      simp only [grazingDiscriminant, real_inner_smul_left, norm_smul,
        Real.norm_eq_abs, HardSphere.CollisionNormal.norm_coe, mul_one, sq_abs]
      ring
    have constantNonzero : epsilon ^ 2 * ‖u‖ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 he.ne') (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
    have subsingleton : radialSet.Subsingleton := by
      intro r hr s hs
      change grazingDiscriminant epsilon (r.1 • (omega : Velocity d)) u = 0 at hr
      change grazingDiscriminant epsilon (s.1 • (omega : Velocity d)) u = 0 at hs
      rw [ray r] at hr
      rw [ray s] at hs
      have coefficientNonzero : ⟪(omega : Velocity d), u⟫_ℝ ^ 2 - ‖u‖ ^ 2 ≠ 0 := by
        intro zero
        rw [zero, mul_zero, zero_add] at hr
        exact constantNonzero hr
      have powers : r.1 ^ 2 = s.1 ^ 2 := by
        apply mul_right_cancel₀ coefficientNonzero
        linarith only [hr, hs]
      exact Subtype.ext ((sq_eq_sq₀ r.2.le s.2.le).mp powers)
    have radialBaseNull :
        ((volume : Measure ℝ).comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) radialSet = 0 := by
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun _ measurable ↦
          (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image' measurable)
        _ radialMeasurable]
      exact (subsingleton.image Subtype.val).measure_zero (volume : Measure ℝ)
    exact withDensity_absolutelyContinuous _ _ radialBaseNull
  have productNull :
      ((HardSphere.collisionSphereMeasure d).prod (Measure.volumeIoiPow (d - 1)))
        (polar ⁻¹' locus) = 0 :=
    measure_prod_null_of_ae_null (locusMeasurable.preimage polarPreserving.measurable)
      (Filter.Eventually.of_forall radialNull)
  exact (polarPreserving.measure_preimage locusMeasurable.nullMeasurableSet).symm.trans productNull

/-- The closed discriminant majorant is null in actual incoming pair-phase
volume. The entire zero-relative-velocity diagonal is included, not excluded. -/
theorem volume_definition73IncomingGrazingDiscriminant_zero
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (volume : Measure (PhasePoint d × PhasePoint d))
      {phases | ⟪phases.1.1 - phases.2.1, phases.1.2 - phases.2.2⟫_ℝ ^ 2 -
        (‖phases.1.1 - phases.2.1‖ ^ 2 - epsilon ^ 2) *
          ‖phases.1.2 - phases.2.2‖ ^ 2 = 0} = 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let coordinates := (HardSphere.phasePairReorder (d := d)).trans MeasurableEquiv.prodComm
  have coordinatePreserving : MeasurePreserving coordinates
      (volume : Measure (PhasePoint d × PhasePoint d))
      ((volume : Measure (Velocity d × Velocity d)).prod
        (volume : Measure (Position d × Position d))) :=
    measurePreserving_swap.comp (HardSphere.measurePreserving_phasePairReorder (d := d))
  let bad : Set ((Velocity d × Velocity d) × (Position d × Position d)) :=
    {pair | grazingDiscriminant epsilon (pair.2.1 - pair.2.2) (pair.1.1 - pair.1.2) = 0}
  have badMeasurable : MeasurableSet bad := by
    exact measurableSet_eq_fun (by unfold grazingDiscriminant; fun_prop) measurable_const
  have diagonalNull : (volume : Measure (Velocity d × Velocity d))
      {velocities | velocities.1 = velocities.2} = 0 := by
    change ((volume : Measure (Velocity d)).prod (volume : Measure (Velocity d)))
      {velocities | velocities.1 = velocities.2} = 0
    apply measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_fst measurable_snd)
    apply Filter.Eventually.of_forall
    intro firstVelocity
    change (volume : Measure (Velocity d)) {secondVelocity | firstVelocity = secondVelocity} = 0
    simpa only [Set.ofPred_eq_eq_singleton'] using
      (measure_singleton firstVelocity : (volume : Measure (Velocity d)) {firstVelocity} = 0)
  have differentAE : ∀ᵐ velocities : Velocity d × Velocity d,
      velocities.1 ≠ velocities.2 := by
    simpa only [Set.mem_ofPred_eq] using measure_eq_zero_iff_ae_notMem.mp diagonalNull
  have productNull :
      ((volume : Measure (Velocity d × Velocity d)).prod
        (volume : Measure (Position d × Position d))) bad = 0 := by
    apply measure_prod_null_of_ae_null badMeasurable
    filter_upwards [differentAE] with velocities different
    let u := velocities.1 - velocities.2
    have nonzero : u ≠ 0 := sub_ne_zero.mpr different
    let locus : Set (Velocity d) := {x | grazingDiscriminant epsilon x u = 0}
    have locusMeasurable : MeasurableSet locus :=
      measurableSet_eq_fun (by unfold grazingDiscriminant; fun_prop) measurable_const
    have positionNull : (volume : Measure (Velocity d)) locus = 0 :=
      volume_definition73AffineContactDiscriminant_zero hd he u nonzero
    change ((volume : Measure (Position d)).prod (volume : Measure (Position d)))
      {positions | grazingDiscriminant epsilon (positions.1 - positions.2) u = 0} = 0
    apply measure_prod_null_of_ae_null
      (measurableSet_eq_fun (by unfold grazingDiscriminant; fun_prop) measurable_const)
    apply Filter.Eventually.of_forall
    intro firstPosition
    exact ((measurePreserving_sub_left (volume : Measure (Position d)) firstPosition).measure_preimage
      locusMeasurable.nullMeasurableSet).trans positionNull
  have preimageNull : (volume : Measure (PhasePoint d × PhasePoint d))
      (coordinates ⁻¹' bad) = 0 :=
    (coordinatePreserving.measure_preimage badMeasurable.nullMeasurableSet).trans productNull
  exact preimageNull

/-- The actual incoming pair-phase volume gives zero mass to the literal
existence of a grazing radius contact at ANY real time, including stationary inputs. -/
theorem volume_definition73IncomingGrazingPhasePair
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (volume : Measure (PhasePoint d × PhasePoint d))
      {phases | ∃ time : ℝ,
        ‖(phases.1.1 - phases.2.1) + time • (phases.1.2 - phases.2.2)‖ = epsilon ∧
          ⟪(phases.1.1 - phases.2.1) + time • (phases.1.2 - phases.2.2),
            phases.1.2 - phases.2.2⟫_ℝ = 0} = 0 := by
  apply measure_mono_null (t := {phases : PhasePoint d × PhasePoint d |
    ⟪phases.1.1 - phases.2.1, phases.1.2 - phases.2.2⟫_ℝ ^ 2 -
      (‖phases.1.1 - phases.2.1‖ ^ 2 - epsilon ^ 2) *
        ‖phases.1.2 - phases.2.2‖ ^ 2 = 0}) ?_
    (volume_definition73IncomingGrazingDiscriminant_zero hd he)
  rintro phases ⟨time, radius, tangent⟩
  exact definition73AffineContactDiscriminant_eq_zero_of_grazing epsilon
    (phases.1.1 - phases.2.1) (phases.1.2 - phases.2.2) time radius tangent

end

end Boltzmann.Molecule
