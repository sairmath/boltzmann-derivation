module

public import Boltzmann.Molecule.AssociatedReductionClockOrigin

/-!
# Actual C-only reduction times are injective

Locked source: arXiv:2408.07818v3, Definition 3.7(2), Definition 3.8(2),
Definition 3.22 and Remark 3.24, printed pages 27--28 and 32--33.
An actual associated reduction is bijective on collisions. Collision
occurrences use their literal time as identity, so this existing
bijection forces distinct C-atoms to have distinct event times. When
every original atom is C, the full event-time map is therefore injective.
Adding the same actual clock origin preserves this injectivity.

This fact is derived from the actual reduction certificate, not from
the parent order or the whole real domain D. It does not prove that an
arbitrary regular C-state has injective times, nor that its exceptional
tie set is null for the singular measure. There is no assertion for
arbitrary O-atoms and no prescribed-dynamics or physical-indicator claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

open scoped NNReal

variable {data : MoleculeData} {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
  {gamma : HardSphere.RawTrajectory d N}

/-- The actual collision occurrence equivalence makes all event times
injective when the original molecule is C-only. -/
theorem eventTime_injective_of_isCMolecule
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule) : Function.Injective r.events.eventTime := by
  intro first second equal
  have collisionEqual :
      r.events.collisionEquiv ⟨first, hC first⟩ =
        r.events.collisionEquiv ⟨second, hC second⟩ := by
    apply Subtype.ext
    exact (r.events.collision_time ⟨first, hC first⟩).symm.trans
      (equal.trans (r.events.collision_time ⟨second, hC second⟩))
  exact congrArg Subtype.val (r.events.collisionEquiv.injective collisionEqual)

/-- The existing absolute-clock atom times of an actual C-only
reduction are injective, by cancellation of the single clock origin. -/
theorem absoluteClockAtomTimes_injective_of_isCMolecule
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (hC : data.incidence.IsCMolecule) : Function.Injective r.absoluteClockAtomTimes := by
  intro first second equal
  apply r.eventTime_injective_of_isCMolecule hC
  apply Subtype.ext
  change (r.events.eventTime first : ℝ) + r.realClockOrigin =
    (r.events.eventTime second : ℝ) + r.realClockOrigin at equal
  exact add_right_cancel equal

end Boltzmann.Molecule.AssociatedTopologicalReduction
