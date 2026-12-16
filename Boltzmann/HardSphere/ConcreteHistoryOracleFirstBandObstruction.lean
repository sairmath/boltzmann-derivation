module

public import Boltzmann.HardSphere.HistoryOracleFirstLayerObstruction
public import Boltzmann.Molecule.Definition73HeadOnCollisionExample
public import Boltzmann.Molecule.AssociatedPrescribedRelayer

/-!
# An inhabited colliding first-layer history after the author correction

The explicit head-on trajectory still collides at tau/4 before the query
tau/2. This is a positive one-layer history, not an impossible zero-layer
oracle input. The old semantic-unsoundness corollary is retired. Below we
also construct its full prescribed reduction with the original width and
the exact partial horizon, retaining the real collision and all particles.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The existing head-on construction realizes an actual strict-past
collision inside the first layer band, with no geometric premise. -/
theorem exists_admissible_firstBandCollision
    {d : ℕ} (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau : ℝ≥0) (positive : 0 < tau) :
    ∃ gamma : RawTrajectory d 2,
      AdmissibleTrajectory epsilon gamma ∧
        CollisionAt epsilon gamma (tau / 4) ∧
          tau / 4 < tau / 2 ∧ tau / 2 < tau := by
  let time : ℝ≥0 := tau / 4
  let incoming := definition73HeadOnIncoming dimension epsilon time
  have contact := definition73HeadOnIncoming_contact dimension diameter time
  refine ⟨definition73OneCollisionTrajectory epsilon incoming time,
    admissibleTrajectory_definition73OneCollisionTrajectory
      diameter incoming time contact.1 contact.2, ?_, ?_, ?_⟩
  · exact ⟨0, 1, definition73ContactNormal epsilon ((time : ℝ), incoming),
      collisionAtPair_definition73OneCollisionTrajectory
        diameter incoming time contact.1 contact.2⟩
  · exact div_lt_div_of_pos_left positive (by norm_num) (by norm_num)
  · exact div_lt_self positive (by norm_num)

/-- The literal head-on example admits a full prescribed reduction at
half a layer, with a genuine collision in its strict past. No reduction,
contact or event-correspondence premise is supplied. -/
theorem exists_admissible_firstBandCollision_prescribedReduction
    {d : ℕ} (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau : ℝ≥0) (positive : 0 < tau) :
    ∃ gamma : RawTrajectory d 2,
      AdmissibleTrajectory epsilon gamma ∧
      CollisionAt epsilon gamma (tau / 4) ∧
      tau / 4 < tau / 2 ∧ tau / 2 < tau ∧
      Nonempty (PrescribedTopologicalReduction
        (definition73OneCollisionFullMoleculeData 1) epsilon gamma tau (tau / 2)) := by
  let time := tau / 4
  let query := tau / 2
  have queryPositive : 0 < query := div_pos positive (by norm_num)
  have earlier : time < query := div_lt_div_of_pos_left positive (by norm_num) (by norm_num)
  have beforeGrid : query < tau := div_lt_self positive (by norm_num)
  let source := definition73OneCollisionFullMoleculeData 1
  let gamma := definition73OneCollisionTrajectory epsilon
    (definition73HeadOnIncoming dimension epsilon time) time
  let reduction := definition73HeadOnCollisionFullReduction dimension diameter time 1
    (by omega) query queryPositive earlier.le
  have horizon : associatedTransportTime source query = query := by
    change ((1 - 1 + 1 : ℕ) : ℝ≥0) * query = query
    simp
  have layerTimes (atom : source.incidence.Atom) :
      reduction.events.eventTime atom ∈ prescribedLayerTimeWindow source tau query
        (source.layers.atomLayer atom) := by
    have actual := reduction.layer_time atom
    change reduction.events.eventTime atom ∈
      Set.Icc (((1 - 1 : ℕ) : ℝ≥0) * query)
        (((1 - 1 + 1 : ℕ) : ℝ≥0) * query) at actual
    change reduction.events.eventTime atom ∈
      (if (1 : ℕ) < 1 then _ else Set.Icc (((1 - 1 : ℕ) : ℝ≥0) * tau) query)
    simpa using actual
  let prescribed := reduction.toPrescribedWithLayers source.layers source.links tau query
    rfl positive horizon (definition73OneCollisionFullMoleculeData_spec 1).2.1
    (InPrescribedLayerBand.of_first queryPositive beforeGrid.le) layerTimes
  have contact := definition73HeadOnIncoming_contact dimension diameter time
  refine ⟨gamma, admissibleTrajectory_definition73OneCollisionTrajectory diameter
    (definition73HeadOnIncoming dimension epsilon time) time contact.1 contact.2,
    ?_, earlier, beforeGrid, ⟨prescribed⟩⟩
  exact ⟨0, 1, definition73ContactNormal epsilon
    ((time : ℝ), definition73HeadOnIncoming dimension epsilon time),
    collisionAtPair_definition73OneCollisionTrajectory diameter
      (definition73HeadOnIncoming dimension epsilon time) time contact.1 contact.2⟩


end

end Boltzmann.HardSphere
