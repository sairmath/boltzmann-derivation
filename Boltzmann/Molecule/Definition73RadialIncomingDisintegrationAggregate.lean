module

public import Boltzmann.Molecule.Definition73RadialSpatialTimeInversion
public import Boltzmann.Molecule.Definition73RadialContactKernel
public import Boltzmann.Molecule.Definition73IncomingSpatialCoarea

/-!
# Definition 7.3: radius-integrated incoming disintegration identity

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the radial/time calculation in Proposition 7.5, printed page 66.

The radius-integrated radial-time inversion and the fixed-time incoming
spatial coarea identity give the same aggregate measure. The radial-contact
fiber is supported on its actual positive-radius sphere, which identifies
the radius argument of the test function inside that fiber. Tonelli then
retains the original positive-radius integration on both sides.

The contact measure already contains its unnormalized surface area and
radius^(d-1) coefficient. No additional surface factor or reciprocal-flux
factor is inserted. The singular radial-time fiber is integrated only once;
ordinary time volume appears on the spatial-contact side.

The sole dimension premise is the positive dimension needed by spatial
coarea. Relative velocity may be zero and all nonnegative integrals may be
infinite. This is an aggregate identity, not a fixed-radius equality or an
inference of termwise equality from aggregate equality. No global associated
Delta product, chronology, or complete Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual surface-contact integral is jointly measurable in radius
and time. Its incoming restriction uses the same literal half-space for
every radius and the actual s-finite radius kernel. -/
theorem measurable_lintegral_definition73RadialContactMeasure_incoming_radius_time
    {d : ℕ} (u : Velocity d) {G : ℝ × (Velocity d × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    Measurable (fun p : ℝ × ℝ ↦
      ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        G (p.1, (r - p.2 • u, p.2)) ∂definition73RadialContactMeasure d p.1) := by
  let incoming : Set (Velocity d) := {r | ⟪u, r⟫_ℝ < 0}
  have hincoming : MeasurableSet incoming :=
    (isOpen_lt
      (by fun_prop : Continuous (fun r : Velocity d ↦ ⟪u, r⟫_ℝ))
      continuous_const).measurableSet
  letI : IsSFiniteKernel (definition73RadialContactKernel d) :=
    isSFiniteKernel_definition73RadialContactKernel d
  let contactKernel : Kernel (ℝ × ℝ) (Velocity d) :=
    (definition73RadialContactKernel d).comap Prod.fst measurable_fst
  letI : IsSFiniteKernel contactKernel := inferInstance
  have htest : Measurable (fun p : (ℝ × ℝ) × Velocity d ↦
      G (p.1.1, (p.2 - p.1.2 • u, p.1.2))) := hG.comp (by fun_prop)
  have h := htest.lintegral_kernel_prod_right' (κ := contactKernel.restrict hincoming)
  simpa only [Kernel.restrict_apply, contactKernel, Kernel.comap_apply,
    definition73RadialContactKernel_apply] using h

/-- Spatial incoming coarea with the observable's radius replaced by the
actual radius parameter using the proved sphere support of each positive
radial-contact fiber. The outer measure remains ordinary positive-radius
volume, not a second copy of its surface coefficient. -/
theorem lintegral_definition73IncomingSpatialCoarea_radius_test
    {d : ℕ} (hd : 0 < d) (u : Velocity d) (t : ℝ)
    {G : ℝ × (Velocity d × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in {x : Velocity d | ⟪u, x + t • u⟫_ℝ < 0},
        G (‖x + t • u‖, (x, t)) =
      ∫⁻ rho in Ioi (0 : ℝ),
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          G (rho, (r - t • u, t)) ∂definition73RadialContactMeasure d rho := by
  have htest : Measurable (fun x : Velocity d ↦ G (‖x + t • u‖, (x, t))) :=
    hG.comp (by fun_prop)
  calc
    _ = ∫⁻ rho : Ioi (0 : ℝ),
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          G (‖r‖, (r - t • u, t)) ∂definition73RadialContactMeasure d rho.1
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
      simpa only [sub_add_cancel] using
        lintegral_definition73IncomingSpatialCoarea hd u t htest
    _ = ∫⁻ rho : Ioi (0 : ℝ),
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          G (rho.1, (r - t • u, t)) ∂definition73RadialContactMeasure d rho.1
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
      apply lintegral_congr
      intro rho
      have hsphere : ∀ᵐ r ∂definition73RadialContactMeasure d rho.1,
          r ∈ Metric.sphere (0 : Velocity d) rho.1 := by
        rw [ae_iff]
        exact definition73RadialContactMeasure_compl_sphere rho.2
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hsphere] with r hr
      have hnorm : ‖r‖ = rho.1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hr
      rw [hnorm]
    _ = _ := lintegral_subtype_comap (μ := (volume : Measure ℝ))
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun rho : ℝ ↦ ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        G (rho, (r - t • u, t)) ∂definition73RadialContactMeasure d rho)

/-- Exact incoming radial-time/spatial-contact identity after integrating
over positive radius. The two sides use the actual existing measures and
ordinary spatial, time and radius volumes in the displayed order. No
fixed-radius disintegration is claimed or assumed. -/
theorem lintegral_definition73RadialIncomingDisintegration_aggregate
    {d : ℕ} (hd : 0 < d) (u : Velocity d)
    {G : ℝ × (Velocity d × ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ rho in Ioi (0 : ℝ), ∫⁻ x,
        ∫⁻ t, G (rho, (x, t)) ∂definition73RadialTimeMeasure x u rho =
      ∫⁻ rho in Ioi (0 : ℝ), ∫⁻ t,
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          G (rho, (r - t • u, t)) ∂definition73RadialContactMeasure d rho := by
  calc
    _ = ∫⁻ t, ∫⁻ x in {x : Velocity d | ⟪u, x + t • u⟫_ℝ < 0},
        G (‖x + t • u‖, (x, t)) :=
      lintegral_definition73RadialTimeMeasure_radius_position_inversion u hG
    _ = ∫⁻ t, ∫⁻ rho in Ioi (0 : ℝ),
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          G (rho, (r - t • u, t)) ∂definition73RadialContactMeasure d rho := by
      apply lintegral_congr
      intro t
      exact lintegral_definition73IncomingSpatialCoarea_radius_test hd u t hG
    _ = _ := (lintegral_lintegral_swap
      (measurable_lintegral_definition73RadialContactMeasure_incoming_radius_time u hG).aemeasurable).symm

end

end Boltzmann.Molecule
