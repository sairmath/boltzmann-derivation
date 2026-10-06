module

public import Boltzmann.Basic.Measure
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Free flight preserves phase-space volume

Locked source: arXiv:2408.07818v3, Definition 1.1 and equation (1.2),
printed page 3; Appendix A.

Between collisions every particle moves in a straight line at constant
velocity.  The free-flight map `(x, v) ↦ (x + t v, v)` is a shear, hence
preserves Lebesgue measure on phase space; the `N`-particle free flight is
the product of the one-particle shears.  This is the first of the two
building blocks of Liouville's theorem for the hard-sphere flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Measure

noncomputable section

variable {d N : ℕ}

/-- One-particle free flight for time `t`. -/
def phaseFreeFlight (t : ℝ) (z : Boltzmann.PhasePoint d) : Boltzmann.PhasePoint d :=
  (z.1 + t • z.2, z.2)

theorem phaseFreeFlight_zero (z : Boltzmann.PhasePoint d) : phaseFreeFlight 0 z = z := by
  simp [phaseFreeFlight]

theorem phaseFreeFlight_add (s t : ℝ) (z : Boltzmann.PhasePoint d) :
    phaseFreeFlight s (phaseFreeFlight t z) = phaseFreeFlight (s + t) z := by
  refine Prod.ext ?_ rfl
  simp only [phaseFreeFlight, add_smul]
  abel

theorem measurable_phaseFreeFlight (t : ℝ) :
    Measurable (phaseFreeFlight (d := d) t) :=
  (measurable_fst.add (measurable_snd.const_smul t)).prodMk measurable_snd

/-- The skew form of the shear, with the velocity in front. -/
private theorem measurePreserving_skew (t : ℝ) :
    MeasurePreserving
      (fun p : Boltzmann.Velocity d × Boltzmann.Position d => (p.1, p.2 + t • p.1))
      ((volume : Measure (Boltzmann.Velocity d)).prod (volume : Measure (Boltzmann.Position d)))
      ((volume : Measure (Boltzmann.Velocity d)).prod (volume : Measure (Boltzmann.Position d))) :=
  (MeasurePreserving.id _).skew_product
    (g := fun v x => x + t • v)
    (measurable_snd.add (measurable_fst.const_smul t))
    (Filter.Eventually.of_forall fun v => map_add_right_eq_self volume (t • v))

/-- **Free flight preserves one-particle phase volume.** -/
theorem measurePreserving_phaseFreeFlight (t : ℝ) :
    MeasurePreserving (phaseFreeFlight (d := d) t)
      (volume : Measure (Boltzmann.PhasePoint d)) (volume : Measure (Boltzmann.PhasePoint d)) := by
  have hswap₁ : MeasurePreserving (Prod.swap : Boltzmann.PhasePoint d →
      Boltzmann.Velocity d × Boltzmann.Position d)
      ((volume : Measure (Boltzmann.Position d)).prod (volume : Measure (Boltzmann.Velocity d)))
      ((volume : Measure (Boltzmann.Velocity d)).prod (volume : Measure (Boltzmann.Position d))) :=
    measurePreserving_swap
  have hswap₂ : MeasurePreserving (Prod.swap : Boltzmann.Velocity d × Boltzmann.Position d →
      Boltzmann.PhasePoint d)
      ((volume : Measure (Boltzmann.Velocity d)).prod (volume : Measure (Boltzmann.Position d)))
      ((volume : Measure (Boltzmann.Position d)).prod (volume : Measure (Boltzmann.Velocity d))) :=
    measurePreserving_swap
  have hcomp := hswap₂.comp ((measurePreserving_skew (d := d) t).comp hswap₁)
  refine hcomp.congr (measurable_phaseFreeFlight t) (Filter.Eventually.of_forall fun z => ?_)
  rfl

/-- `N`-particle free flight for time `t`. -/
def configurationFreeFlight (t : ℝ) (z : Boltzmann.Configuration d N) :
    Boltzmann.Configuration d N :=
  fun i => phaseFreeFlight t (z i)

theorem configurationFreeFlight_zero (z : Boltzmann.Configuration d N) :
    configurationFreeFlight 0 z = z := by
  funext i
  exact phaseFreeFlight_zero (z i)

theorem configurationFreeFlight_add (s t : ℝ) (z : Boltzmann.Configuration d N) :
    configurationFreeFlight s (configurationFreeFlight t z) =
      configurationFreeFlight (s + t) z := by
  funext i
  exact phaseFreeFlight_add s t (z i)

theorem measurable_configurationFreeFlight (t : ℝ) :
    Measurable (configurationFreeFlight (d := d) (N := N) t) :=
  measurable_pi_lambda _ fun i => (measurable_phaseFreeFlight t).comp (measurable_pi_apply i)

/-- **Free flight preserves `N`-particle phase volume.** -/
theorem measurePreserving_configurationFreeFlight (t : ℝ) :
    MeasurePreserving (configurationFreeFlight (d := d) (N := N) t)
      (volume : Measure (Boltzmann.Configuration d N))
      (volume : Measure (Boltzmann.Configuration d N)) :=
  volume_preserving_pi fun _ => measurePreserving_phaseFreeFlight t

/-- Free flight as a measurable equivalence, inverted by flight for `-t`. -/
def configurationFreeFlightEquiv (t : ℝ) :
    Boltzmann.Configuration d N ≃ᵐ Boltzmann.Configuration d N where
  toFun := configurationFreeFlight t
  invFun := configurationFreeFlight (-t)
  left_inv z := by rw [configurationFreeFlight_add, neg_add_cancel, configurationFreeFlight_zero]
  right_inv z := by rw [configurationFreeFlight_add, add_neg_cancel, configurationFreeFlight_zero]
  measurable_toFun := measurable_configurationFreeFlight t
  measurable_invFun := measurable_configurationFreeFlight (-t)

theorem configurationFreeFlightEquiv_apply (t : ℝ) (z : Boltzmann.Configuration d N) :
    configurationFreeFlightEquiv t z = configurationFreeFlight t z :=
  rfl

theorem measurePreserving_configurationFreeFlightEquiv (t : ℝ) :
    MeasurePreserving (configurationFreeFlightEquiv (d := d) (N := N) t)
      (volume : Measure (Boltzmann.Configuration d N))
      (volume : Measure (Boltzmann.Configuration d N)) :=
  measurePreserving_configurationFreeFlight t

end

end Boltzmann.HardSphere
