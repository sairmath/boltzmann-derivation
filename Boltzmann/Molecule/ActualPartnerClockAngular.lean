module

public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Boltzmann.Molecule.Definition73OverlapClockKernel

/-!
# The actual partner-phase and restored-clock angular law

Locked paper, (9.65)--(9.66), printed pp. 87--88. This is the precise local
law needed after the actual normal-three complement source separates one
partner phase and C2193 restores the original signed clock. It reuses the
proved position/sphere formula, retaining the complete partner/time test,
one incoming flux and the original epsilon surface factor. It neither
normalizes the remaining source nor asserts a complete native-word law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualPartnerClockAngular

open MeasureTheory ProbabilityTheory
open OverlapClockKernel FixedFirstPositionSurface
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- The original overlap clock is unchanged by swapping both actual input
branches. This lets the real site presentation put its partner in either
slot without adding a slot-alignment premise to the angular consumer. -/
theorem overlapClockKernel_branchSwap {d : ℕ} (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    overlapClockKernel d (epsilon, Prod.swap incoming) =
      overlapClockKernel d (epsilon, incoming) := by
  rw [overlapClockKernel_apply, overlapClockKernel_apply]
  have radial := definition73RadialTimeKernel_branchSwap epsilon incoming
  change definition73RadialTimeMeasure (incoming.2.1 - incoming.1.1)
    (incoming.2.2 - incoming.1.2) epsilon =
      definition73RadialTimeMeasure (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) epsilon at radial
  change (definition73RadialTimeMeasure (incoming.2.1 - incoming.1.1)
    (incoming.2.2 - incoming.1.2) epsilon).withDensity
      (fun time => definition73IncomingFlux epsilon (time, Prod.swap incoming)) = _
  rw [radial]
  congr 1
  funext time
  exact definition73IncomingFlux_branchSwap epsilon (time, incoming)

/-- The genuine original overlap clock and partner phase volume, in the
printed time/normal/partner-velocity order. The test can retain arbitrary
external coordinates, including the complete remaining molecule state. -/
theorem lintegral_phase_clock_fixedFirst_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (first : PhasePoint d) {Q : PhasePoint d × ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phase : PhasePoint d, ∫⁻ time, Q (phase, time)
      ∂overlapClockKernel d (epsilon, (first, phase))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (-min (⟪first.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            Q ((first.1 + time • (first.2 - velocity) -
              epsilon • (omega : Velocity d), velocity), time)
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let localIntegral : PhasePoint d → ℝ≥0∞ := fun phase =>
    ∫⁻ time, Q (phase, time) ∂overlapClockKernel d (epsilon, (first, phase))
  let K := (overlapClockKernel d).comap (fun phase : PhasePoint d =>
    (epsilon, (first, phase))) (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI := isSFiniteKernel_overlapClockKernel d
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have hlocal : Measurable localIntegral := by
    have h := hQ.lintegral_kernel_prod_right' (κ := K)
    simpa only [K, Kernel.comap_apply, localIntegral] using h
  let G : (Velocity d × ℝ) × HardSphere.CollisionNormal d → ℝ≥0∞ := fun input =>
    ENNReal.ofReal (-min (⟪first.2 - input.1.1, (input.2 : Velocity d)⟫_ℝ) 0) *
      Q ((first.1 + input.1.2 • (first.2 - input.1.1) -
        epsilon • (input.2 : Velocity d), input.1.1), input.1.2)
  have hG : Measurable G := by
    apply Measurable.mul
    · fun_prop
    · exact hQ.comp (by fun_prop)
  have position (velocity : Velocity d) :
      (∫⁻ x : Velocity d, localIntegral (x, velocity)) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            G ((velocity, time), omega) ∂HardSphere.collisionSphereMeasure d := by
    let test : Velocity d × ((PhasePoint d × PhasePoint d) × ℝ) → ℝ≥0∞ :=
      fun input => Q ((input.1, velocity), input.2.2)
    have htest : Measurable test := hQ.comp (by fun_prop)
    calc
      _ = ∫⁻ x : Velocity d, ∫⁻ output, test (x, output)
          ∂definition73PhaseTimeRegularContactKernel d .O
            (epsilon, (first, (x, velocity))) := by
        apply lintegral_congr
        intro x
        rw [phaseTimeRegularOverlap_eq_map_clock]
        exact (lintegral_map (htest.comp measurable_prodMk_left)
          (measurable_const.prodMk measurable_id)).symm
      _ = _ := lintegral_phaseTimeRegularContact_fixedFirst_position_sphere
        hd he .O first.1 first.2 velocity htest
  have rotate :
      (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ,
        ∫⁻ omega : HardSphere.CollisionNormal d, G ((velocity, time), omega)
          ∂HardSphere.collisionSphereMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        G ((velocity, time), omega) ∂volume ∂HardSphere.collisionSphereMeasure d := by
    calc
      _ = ∫⁻ time : ℝ, ∫⁻ velocity : Velocity d,
          ∫⁻ omega : HardSphere.CollisionNormal d, G ((velocity, time), omega)
            ∂HardSphere.collisionSphereMeasure d :=
        lintegral_lintegral_swap hG.lintegral_prod_right'.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro time
        exact lintegral_lintegral_swap (hG.comp (by fun_prop)).aemeasurable
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ x : Velocity d, localIntegral (x, velocity) :=
      lintegral_prod_symm _ hlocal.aemeasurable
    _ = ∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          G ((velocity, time), omega) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_congr position
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          G ((velocity, time), omega) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value => ENNReal.ofReal (epsilon ^ (d - 1)) * value) rotate

end

end Boltzmann.Molecule.ActualPartnerClockAngular
