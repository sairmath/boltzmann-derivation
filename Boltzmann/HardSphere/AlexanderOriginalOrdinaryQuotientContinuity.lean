module

public import Boltzmann.HardSphere.AlexanderCollisionQuotientTopology
public import Boltzmann.HardSphere.AlexanderOriginalOutgoingGluing
public import Boltzmann.HardSphere.AlexanderOriginalOutgoingRegularity

/-!
# Actual ordinary-quotient continuity with simultaneous disjoint contacts

Every literal original hard-sphere trajectory with positive diameter is
continuous in the genuine ordinary collision quotient. The actual source
laws give the ordinary incoming lift and the full outgoing lift. Their
projections agree by the finite matching-reflection construction, including
all simultaneous label-disjoint collisions. Neither a nonsimultaneity nor
an assumed continuity or gluing certificate is used.

This is continuity in time for a given genuine trajectory. It is not an
initial-data continuity theorem, a quotient atlas, or a residual-domain claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- Every actual original phase path is continuous at each nonnegative time
after ordinary collision gluing. Its incoming left limit and actual full
right limit are identified by proved matching-edge reflections. -/
theorem OriginalHardSphereTrajectory.continuousAt_alexanderCollisionQuotientTrajectoryOfOriginal
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) (a : ℝ≥0) :
    ContinuousAt (original.alexanderCollisionQuotientTrajectoryOfOriginal hε) a := by
  let incoming := original.alexanderOrdinaryConfigurationAtOfOriginal hε
  let outgoing := original.alexanderOrdinaryOutgoingConfigurationAt hε a
  have leftLift : Tendsto incoming (𝓝[≤] a) (𝓝 (incoming a)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    exact original.configurationLeftContinuous a
  have left : ContinuousWithinAt
      (original.alexanderCollisionQuotientTrajectoryOfOriginal hε) (Iic a) a :=
    (continuous_alexanderCollisionQuotientMk hε).continuousAt.tendsto.comp leftLift
  have rightLift : Tendsto incoming (𝓝[>] a) (𝓝 outgoing) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    exact original.tendsto_outgoingConfiguration a
  have projected :=
    (continuous_alexanderCollisionQuotientMk hε).continuousAt.tendsto.comp rightLift
  have glued : alexanderCollisionQuotientMk hε outgoing =
      alexanderCollisionQuotientMk hε (incoming a) :=
    original.alexanderCollisionQuotientMk_outgoingConfiguration hε a
  rw [glued] at projected
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨left, continuousWithinAt_Ioi_iff_Ici.mp projected⟩

/-- A genuine original trajectory is continuous in the ordinary collision
quotient without imposing a global ban on simultaneous collisions. -/
theorem OriginalHardSphereTrajectory.continuous_alexanderCollisionQuotientTrajectoryOfOriginal
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N} {γ : RawTrajectory d N}
    (original : OriginalHardSphereTrajectory ε Z γ) (hε : 0 < ε) :
    Continuous (original.alexanderCollisionQuotientTrajectoryOfOriginal hε) :=
  continuous_iff_continuousAt.mpr
    (original.continuousAt_alexanderCollisionQuotientTrajectoryOfOriginal hε)

end Boltzmann.HardSphere
