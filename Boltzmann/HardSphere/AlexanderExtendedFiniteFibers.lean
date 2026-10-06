module

public import Boltzmann.HardSphere.AlexanderBackwardWordExistence
public import Boltzmann.HardSphere.AlexanderExtendedSemigroup
public import Mathlib.Data.Set.Finite.List

/-!
# Finite fibers from bounded actual reverse collision words

Every actual E-trajectory ending at a fixed incoming phase has its initial
state in one explicit finite candidate set: decode all canonical particle
pair words up to the proved BFK bound. The finite set may contain spurious
candidates, but no actual preimage is omitted. This argument neither
assumes injectivity nor identifies trajectories by cardinality.

The invariant regular-domain flow therefore has finite fibers at EVERY
target, including its explicit stationary exceptional fallback. This is
a statement about that exact representative, not a transfer of pointwise
fiber information across an almost-everywhere equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- An explicit finite superset of all physically possible initial states
for the fixed clock and incoming endpoint. Unphysical words are harmless
extra candidates; they are not asserted to realize trajectories. -/
def alexanderBackwardCandidates {d N : ℕ} (ε : ℝ) (T : ℝ≥0)
    (W : Boltzmann.Configuration d N) : Set (Boltzmann.Configuration d N) :=
  (fun word => alexanderBackwardWordInitial ε word ((T : ℝ), W)) ''
    {word : List (AlexanderBackwardPair N) | word.length ≤ ⌊bFKCollisionBound N⌋₊}

/-- Bounded words in the actual finite unordered-pair alphabet have only
finitely many decoded initial states. -/
theorem finite_alexanderBackwardCandidates {d N : ℕ} (ε : ℝ) (T : ℝ≥0)
    (W : Boltzmann.Configuration d N) :
    (alexanderBackwardCandidates ε T W).Finite :=
  (List.finite_length_le (AlexanderBackwardPair N) ⌊bFKCollisionBound N⌋₊).image _

/-- Every actual E-certificate contributes its true initial phase to the
finite decoder image, by the proved collision bound and exact decoding. -/
theorem ExtendedDynamicsCertificate.initial_mem_backwardCandidates
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (certificate : ExtendedDynamicsCertificate ε Z) (T : ℝ≥0) :
    Z ∈ alexanderBackwardCandidates ε T (certificate.trajectory T) := by
  obtain ⟨word, _actual, bound, decoded⟩ :=
    certificate.exists_bounded_actualBackwardCollisionWord T
  exact ⟨word, Nat.le_floor bound, decoded⟩

/-- Finiteness concerns ALL actual E-trajectories with this endpoint, not
just a chosen conull family. Dimension and positive diameter remain fields
of each actual certificate; no additional inverse or counting premise is
introduced here. -/
theorem finite_initialStates_extended_endpoint
    {d N : ℕ} (ε : ℝ) (T : ℝ≥0) (W : Boltzmann.Configuration d N) :
    {Z | ∃ certificate : ExtendedDynamicsCertificate ε Z,
      certificate.trajectory T = W}.Finite := by
  apply (finite_alexanderBackwardCandidates ε T W).subset
  rintro Z ⟨certificate, endpoint⟩
  rw [← endpoint]
  exact certificate.initial_mem_backwardCandidates T

/-- Every fiber of the invariant actual E-flow representative is finite.
The exceptional stationary fallback contributes at most the target point.
The conclusion is pointwise for all target configurations and times. -/
theorem finite_fiber_alexanderExtendedInvariantFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (W : Boltzmann.Configuration d N) :
    {Z | (alexanderExtendedInvariantRegularRealization hd hε).flowMap T Z = W}.Finite := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  apply ((Set.finite_singleton W).union
    (finite_initialStates_extended_endpoint ε T W)).subset
  intro Z endpoint
  by_cases exceptional : Z ∈ realization.exceptional
  · apply Or.inl
    change Z = W
    change realization.flowMap T Z = W at endpoint
    simpa only [ModifiedDynamicsRegularRealization.flowMap,
      ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left exceptional] using endpoint
  · apply Or.inr
    let certificate := realization.certificate Z exceptional
    refine ⟨certificate, ?_⟩
    have hflow : realization.flowMap T Z = certificate.trajectory T := by
      change realization.extendTrajectory (fun initial _ => initial) Z T = _
      rw [realization.extendTrajectory_eq_certificate _ exceptional]
    exact hflow.symm.trans endpoint

end Boltzmann.HardSphere
