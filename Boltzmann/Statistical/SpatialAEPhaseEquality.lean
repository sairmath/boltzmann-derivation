module

public import Boltzmann.Basic.Measure

/-!
# Spatial-slice AE equality gives phase-space AE equality

Source: locked arXiv:2408.07818v3, complete printed pages 5--7,
the exact phase-space measure and product comparison in equation (1.18).

For two specified measurable extended nonnegative densities, the equality
event is genuinely measurable. The exact product phase volume and measurable
Fubini, including the actual position/velocity swap, identify phase-AE
equality with velocity-AE spatial-AE equality. Equality on EVERY velocity
slice supplies the latter premise without an uncountable intersection of
spatial events. No pointwise equality, velocity continuity, finiteness,
normalization, ordinary-norm invariance or quantitative bound is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Measurability makes the reverse Fubini implication valid for the actual
phase equality event; the velocity-outer order uses the genuine product swap. -/
theorem ae_eq_iff_ae_velocity_ae_position {d : ℕ}
    {f g : PhasePoint d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    f =ᵐ[volume] g ↔
      ∀ᵐ v : Velocity d ∂volume,
        (fun x : Position d ↦ f (x, v)) =ᵐ[volume]
          (fun x : Position d ↦ g (x, v)) := by
  have hevent : MeasurableSet {z : PhasePoint d | f z = g z} :=
    measurableSet_eq_fun hf hg
  rw [phasePoint_volume_eq_prod]
  exact (Measure.ae_prod_iff_ae_ae hevent).trans (Measure.ae_ae_comm hevent)

/-- Every fixed velocity's spatial-AE equality implies phase-AE equality
for the SAME two measurable densities. The spatial events may depend on v. -/
theorem ae_eq_of_forall_velocity_ae_position {d : ℕ}
    {f g : PhasePoint d → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (heq : ∀ v : Velocity d,
      (fun x : Position d ↦ f (x, v)) =ᵐ[volume]
        (fun x : Position d ↦ g (x, v))) :
    f =ᵐ[volume] g :=
  (ae_eq_iff_ae_velocity_ae_position hf hg).mpr (Filter.Eventually.of_forall heq)

end

end Boltzmann.Statistical
