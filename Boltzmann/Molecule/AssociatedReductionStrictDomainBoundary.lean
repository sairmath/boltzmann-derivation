module

public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity

/-!
# Original strict-domain event bounds at the associated horizon

The actual absolute clock and original strict layer domain put EVERY
original C/O event strictly before the unchanged associated horizon.
The actual collision occurrence equivalence then excludes a terminal
collision, without global trajectory admissibility or an endpoint-germ
assumption. Selected overlap clocks remain original event clocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
  {gamma : RawTrajectory d N}
  (actual : AssociatedTopologicalReduction data epsilon gamma tau.1)

/-- Every actual original atom, of either kind, is strictly before the
associated horizon when its original absolute times belong to the strict
domain. No clock injectivity or change of the local time coordinate is used. -/
theorem eventTime_lt_associatedHorizon_of_realDomain
    (domain : actual.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (atom : data.incidence.Atom) :
    actual.events.eventTime atom < associatedTransportTime data tau.1 := by
  have upper := (domain.1 atom).2
  change (actual.events.eventTime atom : ℝ) +
      ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) <
      ((data.layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ) at upper
  have layerBound : ((data.layers.atomLayer atom).1 : ℝ) ≤ data.layers.bounds.ellHi := by
    exact_mod_cast (data.layers.atomLayer atom).le_upper
  have width : (0 : ℝ) ≤ tau.1 := NNReal.coe_nonneg _
  have multiplied := mul_le_mul_of_nonneg_right layerBound width
  apply NNReal.coe_lt_coe.mp
  change (actual.events.eventTime atom : ℝ) <
    ((data.layers.bounds.ellHi - data.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ)
  rw [Nat.cast_add, Nat.cast_sub data.layers.bounds.nonempty, Nat.cast_one]
  nlinarith [upper, multiplied]

/-- The genuine collision occurrence correspondence excludes a collision
at the closed terminal once every original event is strictly earlier. -/
theorem noCollisionAt_associatedHorizon_of_realDomain
    (domain : actual.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    ¬ CollisionAt epsilon gamma (associatedTransportTime data tau.1) := by
  intro collision
  let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau.1) :=
    ⟨associatedTransportTime data tau.1, ⟨⟨zero_le, le_rfl⟩, collision⟩⟩
  let atom := actual.events.collisionEquiv.symm event
  have clock : actual.events.eventTime atom.1 = associatedTransportTime data tau.1 := by
    simpa only [atom, Equiv.apply_symm_apply, CollisionOccurrenceOn.time, event] using
      actual.events.collision_time atom
  exact (ne_of_lt (actual.eventTime_lt_associatedHorizon_of_realDomain domain atom.1)) clock

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
