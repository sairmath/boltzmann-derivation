module

public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Definition 7.3: the actual radius-parametrized radial contact kernel

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the radial contact constraint used in Proposition 7.5, printed page 66.

The existing radial contact measure is jointly measurable in its radius.
The construction retains the literal pushforward of the unnormalized unit
collision sphere by `(epsilon, omega) ↦ epsilon • omega`, weighted by the
existing exact coefficient `ENNReal.ofReal (epsilon ^ (d - 1))`.

Every radius fiber has finite mass. The parametrized kernel is s-finite;
no radius-independent mass bound or probability normalization is asserted.
All real radii and all natural dimensions are retained exactly as in the
existing totalized definition. Physical positive-radius hypotheses are not
silently extended to the nonpositive-radius branches.

This module constructs no time-pullback identification, grazing correction,
global associated Delta measure, or full Proposition 7.5 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

private def parameterizedSphereKernel (d : ℕ) : Kernel ℝ (Velocity d) :=
  ((Kernel.id : Kernel ℝ ℝ) ×ₖ Kernel.const ℝ (HardSphere.collisionSphereMeasure d)).map
    (fun pair : ℝ × HardSphere.CollisionNormal d ↦ pair.1 • (pair.2 : Velocity d))

private instance isFiniteKernel_parameterizedSphereKernel (d : ℕ) :
    IsFiniteKernel (parameterizedSphereKernel d) := by
  unfold parameterizedSphereKernel
  infer_instance

private theorem parameterizedSphereKernel_apply (d : ℕ) (epsilon : ℝ) :
    parameterizedSphereKernel d epsilon =
      (HardSphere.collisionSphereMeasure d).map
        (fun omega : HardSphere.CollisionNormal d ↦ epsilon • (omega : Velocity d)) := by
  have hscale : Measurable
      (fun pair : ℝ × HardSphere.CollisionNormal d ↦ pair.1 • (pair.2 : Velocity d)) := by
    fun_prop
  rw [parameterizedSphereKernel, Kernel.map_apply _ hscale, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hscale measurable_prodMk_left]
  rfl

/-- The radius-parametrized contact kernel built from the actual sphere
pushforward and the original codimension-one coefficient. -/
def definition73RadialContactKernel (d : ℕ) : Kernel ℝ (Velocity d) :=
  (parameterizedSphereKernel d).withDensity
    (fun epsilon _ ↦ ENNReal.ofReal (epsilon ^ (d - 1)))

/-- Exact fiber bridge to the pre-existing radial contact measure, for
every real radius and every natural dimension. -/
theorem definition73RadialContactKernel_apply (d : ℕ) (epsilon : ℝ) :
    definition73RadialContactKernel d epsilon = definition73RadialContactMeasure d epsilon := by
  have hweight : Measurable (Function.uncurry
      (fun epsilon : ℝ ↦ fun _ : Velocity d ↦ ENNReal.ofReal (epsilon ^ (d - 1)))) := by
    fun_prop
  rw [definition73RadialContactKernel, Kernel.withDensity_apply _ hweight,
    withDensity_const, parameterizedSphereKernel_apply, definition73RadialContactMeasure]

/-- The actual radial contact measures form a measurable measure-valued
family; no selected replacement family is introduced. -/
theorem measurable_definition73RadialContactMeasure (d : ℕ) :
    Measurable (definition73RadialContactMeasure d) := by
  simpa only [definition73RadialContactKernel_apply] using
    (show Measurable (fun epsilon : ℝ ↦ definition73RadialContactKernel d epsilon) from
      (definition73RadialContactKernel d).measurable)

/-- S-finiteness follows from the finite actual sphere pushforward and the
pointwise finite `ofReal` coefficient, without a uniform radius bound. -/
theorem isSFiniteKernel_definition73RadialContactKernel (d : ℕ) :
    IsSFiniteKernel (definition73RadialContactKernel d) := by
  unfold definition73RadialContactKernel
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Exact finite mass of each radius fiber. The sphere area and the original
radius exponent are unchanged, including the totalized exceptional cases. -/
theorem definition73RadialContactKernel_mass (d : ℕ) (epsilon : ℝ) :
    definition73RadialContactKernel d epsilon Set.univ =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          (d * volume (Metric.ball (0 : Velocity d) 1)) ∧
      definition73RadialContactKernel d epsilon Set.univ ≠ ⊤ := by
  rw [definition73RadialContactKernel_apply]
  exact definition73RadialContactMeasure_mass d epsilon

/-- Each actual radius fiber is finite. This is deliberately a fiberwise
statement, not the stronger uniform `IsFiniteKernel` assertion. -/
theorem isFiniteMeasure_definition73RadialContactKernel (d : ℕ) (epsilon : ℝ) :
    IsFiniteMeasure (definition73RadialContactKernel d epsilon) :=
  ⟨(definition73RadialContactKernel_mass d epsilon).2.lt_top⟩

/-- Jointly measurable radius/contact observables have measurable integrals
against the actual radius-indexed contact measure. -/
theorem measurable_lintegral_definition73RadialContactMeasure {d : ℕ}
    (Q : ℝ × Velocity d → ℝ≥0∞) (hQ : Measurable Q) :
    Measurable (fun epsilon : ℝ ↦
      ∫⁻ contact, Q (epsilon, contact) ∂definition73RadialContactMeasure d epsilon) := by
  letI : IsSFiniteKernel (definition73RadialContactKernel d) :=
    isSFiniteKernel_definition73RadialContactKernel d
  simpa only [definition73RadialContactKernel_apply] using
    hQ.lintegral_kernel_prod_right' (κ := definition73RadialContactKernel d)

end

end Boltzmann.Molecule
