module

public import Boltzmann.Kinetic.CollisionRealIntegral
public import Boltzmann.Kinetic.IntervalSolutionJointMeasurable

/-!
# Joint measurability of the actual collision operator

Source: locked paper 2408.07818v3, equations (1.13)--(1.14), pages 5--7,
and the complete Proposition A.1 proof, pages 188--189. The collision normal
ranges over the full unit sphere with the existing unnormalized surface
measure. The positive-part kernel, outgoing velocities, and the order of
the velocity and sphere integrals are unchanged.

A jointly measurable parameterized density gives jointly measurable gain
and loss integrands. Tonelli's exact product-integral representations then
give measurability of the existing iterated gain and loss integrals. Their
real difference is the actual collision operator wherever its existing
finiteness certificate is supplied. No new integrability estimate is used.

For the finite interval-classical wrapper, joint density measurability is
already a theorem, not an additional premise. These specializations retain
the literal closed-time subtype, including empty and singleton intervals.
No time-integral finiteness or pointwise Maxwellian estimate is concluded.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

/-- The actual gain integrand is jointly measurable in the family parameter,
phase point, partner velocity, and full-sphere normal. -/
theorem measurable_collisionGainIntegrand_with_parameter
    {F : α → NonnegativePhaseDensity d}
    (hF : Measurable (fun p : α × Boltzmann.PhasePoint d ↦ F p.1 p.2)) :
    Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
        (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      collisionGainIntegrand (F p.1.1) p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hkernel : Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      collisionKernelENNReal p.1.2.2 p.2.1 p.2.2) := by
    unfold collisionKernelENNReal collisionKernel
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hfirst : Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, Boltzmann.HardSphere.postVelocity p.1.2.2 p.2.1
        (p.2.2 : Boltzmann.Velocity d)))) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, Boltzmann.HardSphere.postPartnerVelocity p.1.2.2 p.2.1
        (p.2.2 : Boltzmann.Velocity d)))) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  exact (hkernel.mul (hF.comp hfirst)).mul (hF.comp hsecond)

/-- The actual loss integrand has the same joint measurability, with the
unchanged pre-collisional density factors. -/
theorem measurable_collisionLossIntegrand_with_parameter
    {F : α → NonnegativePhaseDensity d}
    (hF : Measurable (fun p : α × Boltzmann.PhasePoint d ↦ F p.1 p.2)) :
    Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
        (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      collisionLossIntegrand (F p.1.1) p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hkernel : Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      collisionKernelENNReal p.1.2.2 p.2.1 p.2.2) := by
    unfold collisionKernelENNReal collisionKernel
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p : (α × Boltzmann.PhasePoint d) ×
      (Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d) ↦
      (p.1.1, (p.1.2.1, p.2.1))) := by
    fun_prop
  exact (hkernel.mul (hF.comp measurable_fst)).mul (hF.comp hsecond)

/-- The existing iterated gain integral is jointly measurable in its family
parameter and phase point. The bridge uses the exact velocity-times-sphere
product measure and does not require the integral to be finite. -/
theorem measurable_collisionGain_with_parameter
    {F : α → NonnegativePhaseDensity d}
    (hF : Measurable (fun p : α × Boltzmann.PhasePoint d ↦ F p.1 p.2)) :
    Measurable (fun p : α × Boltzmann.PhasePoint d ↦
      collisionGain (F p.1) p.2.1 p.2.2) := by
  have hproduct : Measurable (fun p : α × Boltzmann.PhasePoint d ↦
      ∫⁻ c : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionGainIntegrand (F p.1) p.2.1 p.2.2 c.1 c.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d))) :=
    (measurable_collisionGainIntegrand_with_parameter hF).lintegral_prod_right'
  convert hproduct using 1
  funext p
  exact collisionGain_eq_lintegral_prod
    (hF.comp measurable_prodMk_left) p.2.1 p.2.2

/-- The same exact product-integral bridge gives joint measurability of the
existing iterated loss integral, without a finiteness assumption. -/
theorem measurable_collisionLoss_with_parameter
    {F : α → NonnegativePhaseDensity d}
    (hF : Measurable (fun p : α × Boltzmann.PhasePoint d ↦ F p.1 p.2)) :
    Measurable (fun p : α × Boltzmann.PhasePoint d ↦
      collisionLoss (F p.1) p.2.1 p.2.2) := by
  have hproduct : Measurable (fun p : α × Boltzmann.PhasePoint d ↦
      ∫⁻ c : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionLossIntegrand (F p.1) p.2.1 p.2.2 c.1 c.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d))) :=
    (measurable_collisionLossIntegrand_with_parameter hF).lintegral_prod_right'
  convert hproduct using 1
  funext p
  exact collisionLoss_eq_lintegral_prod
    (hF.comp measurable_prodMk_left) p.2.1 p.2.2

/-- The actual finite-collision operator is jointly measurable. The supplied
certificate is precisely the existing domain evidence for this operator;
there is no additional time-integrability or domination premise. -/
theorem measurable_collisionOperator_with_parameter
    {F : α → NonnegativePhaseDensity d}
    (hF : Measurable (fun p : α × Boltzmann.PhasePoint d ↦ F p.1 p.2))
    (finite : ∀ a : α, ∀ z : Boltzmann.PhasePoint d,
      CollisionIntegralsFinite (F a) z.1 z.2) :
    Measurable (fun p : α × Boltzmann.PhasePoint d ↦
      collisionOperator (F p.1) p.2.1 p.2.2 (finite p.1 p.2)) := by
  exact (ENNReal.measurable_toReal.comp
    (measurable_collisionGain_with_parameter hF)).sub
      (ENNReal.measurable_toReal.comp (measurable_collisionLoss_with_parameter hF))

variable {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}

/-- The actual gain of a finite interval-classical solution is jointly
measurable on exactly its literal closed-time subtype and phase space. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointCollisionGain
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦
      collisionGain (f p.1.1) p.2.1 p.2.2) :=
  measurable_collisionGain_with_parameter
    (F := fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦ f s.1)
    solution.measurable_jointDensity

/-- The actual loss of a finite interval-classical solution is jointly
measurable on the same unchanged carrier, without any extra assumption. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointCollisionLoss
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦
      collisionLoss (f p.1.1) p.2.1 p.2.2) :=
  measurable_collisionLoss_with_parameter
    (F := fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦ f s.1)
    solution.measurable_jointDensity

/-- The actual collision operator of a finite interval-classical solution
is jointly measurable on its literal time subtype. Both joint density
measurability and collision finiteness come from the existing solution. -/
theorem FiniteIntervalClassicalBoltzmannSolution.measurable_jointCollisionOperator
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f) :
    Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
        Boltzmann.PhasePoint d ↦
      collisionOperator (f p.1.1) p.2.1 p.2.2
        (solution.equation.collision_finite p.1.1 p.1.2 p.2)) :=
  measurable_collisionOperator_with_parameter
    (F := fun s : {s : ℝ // s ∈ paperSolutionTimeInterval T} ↦ f s.1)
    solution.measurable_jointDensity
    (fun s z ↦ solution.equation.collision_finite s.1 s.2 z)

end

end Boltzmann.Kinetic
