module

public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# Exact initial clock charts and a uniform absence of lower contact

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 186--188.
The original physical line chart applies inverse free transport at its
OWN clock. Reading its affine pair separation at that SAME clock therefore
recovers exactly the physical initial pair distance, with scalar one.

The already proved initial contact-boundary exclusion consequently works
simultaneously for ALL actual label bijections and ALL real chart clocks
after ONE initial AE quantifier. This is a deterministic identity inside
the full-volume set, not an uncountable union of time-dependent null sets.
It supplies even absence of radius equality, stronger than the strict
lower-contact exclusion needed by a genuine collision word.

All particles, including atom-free lines, are retained. No trajectory,
collision count, Alexander field, chosen-flow measurability or positive
dimension is needed. Only the initial physical configuration is read;
there is no assertion excluding later actual collisions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- The literal affine radius in the inverse-clock chart, evaluated at
that SAME clock, is exactly the original physical pair distance. -/
theorem definition73PhysicalLineClock_contactRadius_eq_physicalDistance
    {M : RawIncidence} {d : ℕ} (labels : NormalizedLineLabeling M)
    (clock : ℝ) (initial : Configuration d M.lineCount)
    (first second : M.Line) :
    let phases := definition73PhysicalLineClockMeasurableEquiv labels clock initial
    ‖(phases first).1 - (phases second).1 +
      clock • ((phases first).2 - (phases second).2)‖ =
      dist (initial (labels first)).1 (initial (labels second)).1 := by
  let phases := definition73PhysicalLineClockMeasurableEquiv labels clock initial
  have reader (line : M.Line) :
      Kinetic.freeTransport clock (phases line) = initial (labels line) := by
    change Kinetic.freeTransport clock
      (Kinetic.freeTransport (-clock) (initial (labels line))) = _
    rw [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
  change ‖(phases first).1 - (phases second).1 +
      clock • ((phases first).2 - (phases second).2)‖ = _
  calc
    ‖(phases first).1 - (phases second).1 +
        clock • ((phases first).2 - (phases second).2)‖ =
        dist (Kinetic.freeTransport clock (phases first)).1
          (Kinetic.freeTransport clock (phases second)).1 := by
      rw [dist_eq_norm]
      congr 1
      dsimp only [Kinetic.freeTransport]
      module
    _ = dist (initial (labels first)).1 (initial (labels second)).1 := by
      rw [reader first, reader second]

/-- ONE initial full-volume set has no radius contact at the OWN clock of
ANY original-label inverse-clock chart. Every real clock follows the AE
quantifier, using the exact identity rather than a time-indexed null union. -/
theorem ae_definition73PhysicalLineClock_allLabels_allClocks_noContact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (labels : NormalizedLineLabeling M) (clock : ℝ) (first second : M.Line),
        let phases := definition73PhysicalLineClockMeasurableEquiv labels clock initial
        ‖(phases first).1 - (phases second).1 +
          clock • ((phases first).2 - (phases second).2)‖ ≠ epsilon := by
  filter_upwards [HardSphere.ae_initialConfiguration_noContact
    (d := d) (N := M.lineCount) he] with initial outside
  intro labels clock first second
  dsimp only
  rw [definition73PhysicalLineClock_contactRadius_eq_physicalDistance]
  exact outside (labels first) (labels second)

end

end Boltzmann.Molecule
