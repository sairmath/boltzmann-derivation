module

public import Boltzmann.Molecule.PhysicalCollisionWordStrictLayers
public import Boltzmann.HardSphere.PhysicalCollisionWordActualStructure

/-!
# Actual finite strict history in the original layered molecule carrier

Locked source: arXiv:2408.07818v3, Definitions 3.1 and 3.7--3.8,
Definition 7.3 and Remark 7.4(1), printed pages 25--28 and 64--67.
The actual physical collision word is extended to a well-formed molecule
using its SAME sorted event clocks and the original chosen closed layers.
The supplied closed ambient horizon ell*tau may exceed the history query;
these are not silently identified.

Literal original grid noncollision strictly BEFORE query is sufficient
for the exact strict associated-time domain. It is an explicit premise,
not an AE consequence of finite regularity. No condition excludes a
collision at the query itself, which is absent from the strict word.
No trajectory identity, full reduction or repaired first-band oracle is
claimed. All original particles and isolated lines are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.RegularTrajectoryOn

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1)

/-- Original physical events with their actual sorted clocks, closed
chosen layers, no links and every original particle as a root line. -/
def strictPastCollisionWordMoleculeData : MoleculeData :=
  physicalCollisionWordMoleculeData regular.strictPastCollisionOrderedPairs ell ellPositive tau
    (fun event => regular.strictPastCollisionTime
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event))
    (fun event => (regular.strictPastCollisionTime_spec
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).2.le.trans queryBound)

/-- All original combinatorial and layer well-formedness obligations are
derived from the actual sorted strict history, without a supplied molecule. -/
theorem strictPastCollisionWordMoleculeData_wellFormed :
    (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).WellFormed := by
  apply physicalCollisionWordMoleculeData_wellFormed
  intro first second ordered
  exact regular.strictMono_strictPastCollisionTime (show
    Fin.cast regular.strictPastCollisionOrderedPairs_length first <
      Fin.cast regular.strictPastCollisionOrderedPairs_length second from ordered)

/-- The clock on each actual nominal atom is precisely its old actual
event time; the ambient molecule's closed-window law is derived. -/
theorem strictPastCollisionWordMoleculeData_layer_time
    (atom : (physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs).Atom) :
    regular.strictPastCollisionWordAtomTime atom ∈ layerTimeWindow tau.1
      ((regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).layers.atomLayer
        atom) :=
  physicalCollisionWordMoleculeData_layer_time _ _ _ _ _ _ atom

/-- The molecule has the explicitly supplied ambient horizon, not a
silently rounded or redefined history query. -/
theorem strictPastCollisionWordMoleculeData_horizon :
    reductionHorizon
        (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound) tau.1 =
      (ell : ℝ≥0) * tau.1 := rfl

/-- The original event-time tuple is injective on the SAME actual atoms. -/
theorem strictPastCollisionWordMoleculeData_realTime_injective :
    Function.Injective (fun atom :
      (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).incidence.Atom =>
        (regular.strictPastCollisionWordAtomTime atom : ℝ)) := by
  intro first second equal
  exact regular.strictPastCollisionWordAtomTime_injective (NNReal.coe_injective equal)

/-- Exact strict D follows from actual noncollision at the finite original
layer grid before the query. A collision AT query is still permitted. -/
theorem strictPastCollisionWordMoleculeData_mem_realAssociatedTimeDomain
    (noGrid : ∀ index : ℕ, index ≤ ell → (index : ℝ≥0) * tau.1 < query →
      ¬ Boltzmann.HardSphere.CollisionAt epsilon gamma ((index : ℝ≥0) * tau.1)) :
    (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) ∈
      definition73RealAssociatedTimeDomain
        (regular.strictPastCollisionWordMoleculeData ell ellPositive tau queryBound).layers tau := by
  apply (physicalCollisionWordMoleculeData_mem_realAssociatedTimeDomain_iff
    regular.strictPastCollisionOrderedPairs ell ellPositive tau
    (fun event => regular.strictPastCollisionTime
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event))
    (fun event => (regular.strictPastCollisionTime_spec
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)).2.le.trans queryBound)
    (by
      intro first second ordered
      exact regular.strictMono_strictPastCollisionTime (show
        Fin.cast regular.strictPastCollisionOrderedPairs_length first <
          Fin.cast regular.strictPastCollisionOrderedPairs_length second from ordered))).mpr
  intro event index indexBound sameTime
  have actual := regular.strictPastCollisionTime_spec
    (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
  rw [sameTime] at actual
  exact noGrid index indexBound actual.2 actual.1

end

end Boltzmann.HardSphere.RegularTrajectoryOn
