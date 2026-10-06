module

public import Boltzmann.HardSphere.Section15CausalCapGoodAgreement
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Causal agreement in every original physical particle sector

Source: arXiv:2408.07818v3, Definitions 3.1, 3.7, 4.3 and 4.6,
printed pages 25, 27 and 35--36. The auxiliary line-word interfaces can
be instantiated on the existing empty physical-word incidence for any
particle number N. Every original particle remains a separate empty line;
the original Fin N labels are recovered by the constructor's own inverse.

Its line count is DEFINITIONALLY N. Thus the physical configurations,
trajectories and their volume measure below are the original ones, not
images of an equivalence, padded sectors or a factorial-normalized measure.
The empty auxiliary word does not replace the actual E collision history:
all cap hypotheses still concern that trajectory's true strict-past word.

These wrappers retain one initial AE set before all caps, supplied finite
E/T certificates and queries. They remove the auxiliary molecule and
labeling parameters, but do not supply an existence or finiteness theorem,
identify a grand-canonical error, or assert equation (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

/-- The existing literal empty word has all N original particle lines.
It is only the coordinate carrier, not a replacement physical history. -/
abbrev section15PhysicalSectorCarrier (N : ℕ) : RawIncidence :=
  physicalCollisionWordRawIncidence (N := N) []

/-- Decode the literal constructor line names to the original Fin N labels. -/
def section15PhysicalSectorLabels (N : ℕ) :
    NormalizedLineLabeling (section15PhysicalSectorCarrier N) :=
  (physicalCollisionWordLineEquivIdentity (N := N) []).symm

/-- No particle is omitted or added; configurations need no cast or transport. -/
theorem section15PhysicalSectorCarrier_lineCount (N : ℕ) :
    (section15PhysicalSectorCarrier N).lineCount = N := rfl

/-- Naming and then labeling recovers the exact original particle index. -/
theorem section15PhysicalSectorLabels_naming {N : ℕ} (particle : Fin N) :
    section15PhysicalSectorLabels N
        (physicalCollisionWordLineEquivIdentity (N := N) [] particle) = particle :=
  (physicalCollisionWordLineEquivIdentity (N := N) []).symm_apply_apply particle

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

/-- The genuine cap-good E/T comparison on the original N-particle
configuration space, without an auxiliary molecule or labeling input. -/
theorem section15_ae_physicalSector_causal_eq_extended_of_caps
    {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (Lambda Gamma : ℕ) (extended : ExtendedDynamicsCertificate epsilon initial)
        (truncated : ModifiedDynamicsCertificate epsilon
          (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
        (query : ℝ≥0)
        (regularE : RegularTrajectoryOn epsilon extended.trajectory query)
        (_regularT : RegularTrajectoryOn epsilon truncated.trajectory query),
        (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section15ComponentCaps
          Lambda Gamma →
        extended.trajectory query = truncated.trajectory query := by
  filter_upwards [section15_ae_causal_eq_extended_of_caps
    (M := section15PhysicalSectorCarrier N) hd he] with initial agreement
  intro Lambda Gamma extended truncated query regularE regularT bounded
  exact agreement Lambda Gamma extended truncated query regularE regularT
    (section15PhysicalSectorLabels N) bounded

/-- Final caps imply equality at all earlier incoming times in the SAME
original physical sector. No claim is made about a post-collision update
at a first disabled event. -/
theorem section15_ae_physicalSector_causal_eq_extended_through_cap_good_horizon
    {d N : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ (Lambda Gamma : ℕ) (extended : ExtendedDynamicsCertificate epsilon initial)
        (truncated : ModifiedDynamicsCertificate epsilon
          (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
        (horizon : ℝ≥0)
        (regularE : RegularTrajectoryOn epsilon extended.trajectory horizon)
        (_regularT : RegularTrajectoryOn epsilon truncated.trajectory horizon),
        (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section15ComponentCaps
          Lambda Gamma →
        ∀ query : ℝ≥0, query ≤ horizon →
          extended.trajectory query = truncated.trajectory query := by
  filter_upwards [section15_ae_causal_eq_extended_through_cap_good_horizon
    (M := section15PhysicalSectorCarrier N) hd he] with initial agreement
  intro Lambda Gamma extended truncated horizon regularE regularT bounded
  exact agreement Lambda Gamma extended truncated horizon regularE regularT
    (section15PhysicalSectorLabels N) bounded

end Boltzmann.HardSphere

end
