module

public import Boltzmann.Basic.PhaseSpace

/-!
# Lebesgue-measure conventions

The paper integrates over labeled copies of `ℝ^(2dN)`. This file records the
corresponding mathlib volume measures and proves that the nested
Euclidean/product/function representation introduces no scalar normalization.
-/

@[expose] public section

namespace Boltzmann

open MeasureTheory

/-- Raw position or velocity coordinates. -/
abbrev EuclideanCoordinates (d : ℕ) := Fin d → ℝ

/-- Raw coordinates for one phase point. -/
abbrev PhaseCoordinates (d : ℕ) :=
  EuclideanCoordinates d × EuclideanCoordinates d

/-- The coordinate map from the Euclidean one-particle phase space. -/
def phaseCoordinates (d : ℕ) : PhasePoint d → PhaseCoordinates d :=
  fun z => (WithLp.ofLp z.1, WithLp.ofLp z.2)

/-- The volume on a phase point is the product of position and velocity volumes. -/
theorem phasePoint_volume_eq_prod (d : ℕ) :
    (volume : Measure (PhasePoint d)) =
      (volume : Measure (Position d)).prod (volume : Measure (Velocity d)) :=
  Measure.volume_eq_prod _ _

/-- The phase-coordinate map preserves the exact product Lebesgue measure. -/
theorem measurePreserving_phaseCoordinates (d : ℕ) :
    MeasurePreserving (phaseCoordinates d) := by
  convert!
    MeasurePreserving.prod
      (PiLp.volume_preserving_ofLp (Fin d))
      (PiLp.volume_preserving_ofLp (Fin d))

/-- Raw coordinates for a labeled `N`-particle configuration. -/
abbrev ConfigurationCoordinates (d N : ℕ) := Fin N → PhaseCoordinates d

/-- The coordinate map for a labeled `N`-particle configuration. -/
def configurationCoordinates (d N : ℕ) :
    Configuration d N → ConfigurationCoordinates d N :=
  fun z i => phaseCoordinates d (z i)

/-- Configuration volume is the finite product of one-particle phase volume. -/
theorem configuration_volume_eq_pi (d N : ℕ) :
    (volume : Measure (Configuration d N)) =
      Measure.pi (fun _ : Fin N => (volume : Measure (PhasePoint d))) :=
  MeasureTheory.volume_pi

/-- The configuration-coordinate map preserves the exact labeled Lebesgue measure. -/
theorem measurePreserving_configurationCoordinates (d N : ℕ) :
    MeasurePreserving (configurationCoordinates d N) := by
  change MeasurePreserving
    (fun (z : Configuration d N) (i : Fin N) => phaseCoordinates d (z i))
  exact MeasureTheory.volume_preserving_pi
    (fun _ : Fin N => measurePreserving_phaseCoordinates d)

end Boltzmann
