module

public import Boltzmann.HardSphere.AlexanderOriginalUniqueness
public import Boltzmann.HardSphere.AlexanderOriginalTrajectory

/-!
# Almost-everywhere well-posedness of the actual original trajectories

The existing physical construction supplies existence. The source-level
uniqueness theorem now quantifies over every literal original trajectory,
without assuming modified admissibility or any regularity certificate for
the comparison path. Thus the generic collision properties apply to every
original trajectory at a generic nonoverlapping initial configuration.

These are forward-time Euclidean statements. A measurable, invertible,
measure-preserving all-real-time flow remains a separate theorem; it is
not asserted by existence and uniqueness of these paths alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

/-- Outside the explicit proved null set, a nonoverlapping configuration
has exactly one literal original hard-sphere trajectory. Only the source
dimension and positive diameter accompany the displayed initial carrier
and explicit exceptional-set exclusion. -/
theorem originalHardSphereTrajectory_existsUnique_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (initial : Boltzmann.Nonoverlap ε Z) :
    ∃! γ : RawTrajectory d N, OriginalHardSphereTrajectory ε Z γ := by
  obtain ⟨constructed, _, _, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      hd hε (extendedGoverningProperty d N ε) Z regular
  let c : ExtendedDynamicsCertificate ε Z := constructed
  have original := c.originalHardSphereTrajectory_of_notMem_exceptional regular initial
  exact ⟨c.trajectory, original, fun _ other => other.trajectory_eq original hε⟩

/-- For almost every point of the literal nonoverlap carrier, existence
and uniqueness hold among all original trajectories. No admissibility,
local finiteness, nongrazing, or no-simultaneity condition is assumed of
the candidate trajectory. -/
theorem originalHardSphereTrajectory_existsUnique_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∃! γ : RawTrajectory d N, OriginalHardSphereTrajectory ε Z γ := by
  filter_upwards [originalHardSphereTrajectory_exists_ae (N := N) hd hε] with Z hex
  obtain ⟨γ, original, _, _⟩ := hex
  exact ⟨γ, original, fun _ other => other.trajectory_eq original hε⟩

/-- At almost every nonoverlapping initial configuration, every original
trajectory has no simultaneous distinct unordered collision pairs and
obeys the BFK bound on its actual collision carrier. These properties are
conclusions transferred by proved trajectory equality, not candidate
premises or a cardinality-based identification of events. -/
theorem originalHardSphereTrajectory_collision_properties_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      ∀ γ : RawTrajectory d N, OriginalHardSphereTrajectory ε Z γ →
        NoSimultaneousCollisions ε γ ∧
          OriginalGlobalCollisionBound ε γ (bFKCollisionBound N) := by
  filter_upwards [originalHardSphereTrajectory_exists_ae (N := N) hd hε] with Z hex
  obtain ⟨reference, original, noSimultaneous, bound⟩ := hex
  intro γ other
  have equal : γ = reference := other.trajectory_eq original hε
  simpa only [equal] using And.intro noSimultaneous bound

end Boltzmann.HardSphere
