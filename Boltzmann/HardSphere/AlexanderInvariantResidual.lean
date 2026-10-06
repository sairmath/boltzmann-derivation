module

public import Boltzmann.HardSphere.AlexanderOriginalTwoSidedSplice
public import Boltzmann.HardSphere.AlexanderTwoSidedRegularSet
public import Boltzmann.HardSphere.AlexanderOriginalInvariantCarrier

/-!
# Residuality of the unchanged actual original invariant carrier

Two actual whole forward trajectories, one through the phase and one
through its velocity reversal, give arbitrarily long true physical pasts
by the outgoing-corrected reverse-prefix splice. The resulting preimage
phase is proved to have an original future; no exceptional-set exclusion
or other regularity assumption is imposed on that preimage.

The explicit two-sided regular witness supplies both trajectories by the
already proved source existence theorem. Its genuine relative residuality
then passes upward to the EXISTING integer-past core. That core is neither
redefined nor restricted to contact-free points. Quotient-category and
smooth-atlas statements remain separate from this ambient-subtype result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Set
open scoped NNReal Topology

/-- Actual forward futures on both velocity sides give a genuine
original-domain preimage at every nonnegative real time. The incoming
preimage uses reversal of the actual outgoing phase at that time. -/
theorem OriginalHardSphereTrajectory.exists_originalFlow_preimage_of_reverse_future
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    {α ρ : RawTrajectory d N}
    (forward : OriginalHardSphereTrajectory ε Z α)
    (backward : OriginalHardSphereTrajectory ε (reverseConfigurationVelocities Z) ρ)
    (hε : 0 < ε)
    (strictFree : ∀ i j : Fin N, i ≠ j → ε < dist (Z i).1 (Z j).1)
    (T : ℝ≥0) :
    ∃ X : Boltzmann.Configuration d N,
      OriginalDynamicsExistsAt ε X ∧ alexanderOriginalFlow ε T X = Z := by
  have actual := backward.twoSidedSplice_original forward hε strictFree T
  refine ⟨reverseConfigurationVelocities (backward.outgoingConfiguration T),
    ⟨backward.twoSidedSplice α T, actual⟩, ?_⟩
  calc
    alexanderOriginalFlow ε T
        (reverseConfigurationVelocities (backward.outgoingConfiguration T)) =
        backward.twoSidedSplice α T T :=
      (congrFun (actual.eq_alexanderOriginalTrajectory hε) T).symm
    _ = Z := backward.twoSidedSplice_horizon hε strictFree α T

/-- The explicit residual witness lies in the original invariant carrier
by actual whole-future construction on both sides and true physical
preimages. No new premise is imposed on the integer-past core. -/
theorem alexanderTwoSidedRegularSet_subset_originalInvariantCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    alexanderTwoSidedRegularSet d N ε ⊆ alexanderOriginalInvariantCarrier d N ε := by
  intro Z member
  obtain ⟨physical, regular, reversedRegular⟩ := mem_alexanderTwoSidedRegularSet_iff.mp member
  obtain ⟨α, forward, _uniqueForward⟩ :=
    originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε Z regular physical
  have reversedPhysical : Boltzmann.Nonoverlap ε (reverseConfigurationVelocities Z) := physical
  obtain ⟨ρ, backward, _uniqueBackward⟩ :=
    originalHardSphereTrajectory_existsUnique_of_notMem_exceptional hd hε
      (reverseConfigurationVelocities Z) reversedRegular reversedPhysical
  refine ⟨⟨α, forward⟩, ?_⟩
  intro n
  exact forward.exists_originalFlow_preimage_of_reverse_future backward hε
    (alexanderTwoSidedRegularSet_strictlySeparated member) (n : ℝ≥0)

/-- The SAME past-complete carrier already used for the actual real-time
group is residual in the entire literal nonoverlap subtype. Its incoming
collision states are retained; only the sufficient witness is free. -/
theorem alexanderOriginalInvariantCarrier_mem_residual_nonoverlap
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    (Subtype.val : Boltzmann.nonoverlapSet d N ε → Boltzmann.Configuration d N) ⁻¹'
      alexanderOriginalInvariantCarrier d N ε ∈ residual (Boltzmann.nonoverlapSet d N ε) := by
  apply Filter.mem_of_superset (alexanderTwoSidedRegularSet_mem_residual_nonoverlap hε)
  intro Z member
  exact alexanderTwoSidedRegularSet_subset_originalInvariantCarrier hd hε member

/-- Relative density of the unchanged physical invariant domain,
including approximation of boundary configurations, follows from the
explicit two-sided witness and its independently proved full support. -/
theorem nonoverlap_subset_closure_alexanderOriginalInvariantCarrier
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    Boltzmann.nonoverlapSet d N ε ⊆ closure (alexanderOriginalInvariantCarrier d N ε) :=
  (nonoverlap_subset_closure_alexanderTwoSidedRegularSet hε).trans
    (closure_mono (alexanderTwoSidedRegularSet_subset_originalInvariantCarrier hd hε))

end Boltzmann.HardSphere
