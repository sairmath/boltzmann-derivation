module

public import Boltzmann.HardSphere.AlexanderExtendedZeroChronology
public import Boltzmann.HardSphere.AlexanderOriginalBranchChronology

/-!
# Open one-collision chronology for E-dynamics with overlaps

The selected pair has its actual strict incoming root. Every DIFFERENT
unordered pair is tested only for an E-enabled incoming contact, on the
two whole compact flights. No nonoverlap condition is imposed on those
pairs. In particular an outgoing transparent crossing is permitted.

The selected pair is excluded in BOTH orientations. The outgoing flight
includes its updated time-zero endpoint, so another contact enabled by the
selected reflection cannot be silently skipped. These are actual geometric
open sets; recognition along physical E-trajectories is a separate lemma.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- The literal non-strict E-enabled locus for every unordered pair other
than the selected one. Both orientations of the selected pair are removed. -/
def extendedOtherEnabledContactLocus {d N : ℕ} (ε : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  ⋃ k : Fin N, ⋃ l : Fin N,
    {Z | ActiveContact ε Z k l ∧ contactNormalVelocityScalar Z k l ≤ 0 ∧
      ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))}

/-- Other-pair enabled contacts form a closed set. There are finitely
many physical labels, and the incoming scalar inequality is non-strict. -/
theorem isClosed_extendedOtherEnabledContactLocus {d N : ℕ}
    (ε : ℝ) (i j : Fin N) :
    IsClosed (extendedOtherEnabledContactLocus (d := d) ε i j) := by
  apply isClosed_iUnion_of_finite
  intro k
  apply isClosed_iUnion_of_finite
  intro l
  by_cases other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))
  · simp only [other, not_false_eq_true, and_true]
    exact (isClosed_setOf_activeContact ε k l).inter
      (isClosed_le (continuous_contactNormalVelocityScalar k l) continuous_const)
  · simp only [other, and_false, Set.ofPred_false]
    exact isClosed_empty

/-- The full geometric E one-collision window. Other-pair overlaps and
transparent outgoing contacts are not excluded by an ordinary-flow test. -/
def extendedOneCollisionChronologyDomain {d N : ℕ} (ε T : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  {Z | 0 < ε ∧ i ≠ j ∧ 0 < T ∧ Z ∈ oneCollisionDomain ε T i j ∧
    ∀ u ∈ Icc (0 : ℝ) 1,
      oneCollisionIncomingFlight ε i j Z u ∉ extendedOtherEnabledContactLocus ε i j ∧
      oneCollisionOutgoingFlight ε T i j Z u ∉ extendedOtherEnabledContactLocus ε i j}

/-- Actual root and normal continuity, the closed non-strict enabled
locus, and the two compact flights prove openness of the E chronology.
No continuity or branch-selection premise is supplied by the caller. -/
theorem isOpen_extendedOneCollisionChronologyDomain {d N : ℕ}
    (ε T : ℝ) (i j : Fin N) :
    IsOpen (extendedOneCollisionChronologyDomain (d := d) ε T i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Z domain
  rcases domain with ⟨hε, distinct, positive, base, other⟩
  have uniform : ∀ᶠ W in 𝓝 Z, ∀ u ∈ Icc (0 : ℝ) 1,
      oneCollisionIncomingFlight ε i j W u ∉ extendedOtherEnabledContactLocus ε i j ∧
      oneCollisionOutgoingFlight ε T i j W u ∉ extendedOtherEnabledContactLocus ε i j := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have incoming := continuousAt_oneCollisionIncomingFlight base u
    have outgoing := continuousAt_oneCollisionOutgoingFlight distinct base u
    have openComplement := (isClosed_extendedOtherEnabledContactLocus (d := d) ε i j).isOpen_compl
    have incomingEventually : ∀ᶠ p : Boltzmann.Configuration d N × ℝ in 𝓝 (Z, u),
        oneCollisionIncomingFlight ε i j p.1 p.2 ∉ extendedOtherEnabledContactLocus ε i j :=
      incoming.preimage_mem_nhds (openComplement.mem_nhds (other u hu).1)
    have outgoingEventually : ∀ᶠ p : Boltzmann.Configuration d N × ℝ in 𝓝 (Z, u),
        oneCollisionOutgoingFlight ε T i j p.1 p.2 ∉ extendedOtherEnabledContactLocus ε i j :=
      outgoing.preimage_mem_nhds (openComplement.mem_nhds (other u hu).2)
    exact incomingEventually.and outgoingEventually
  filter_upwards [(isOpen_oneCollisionDomain ε T i j).mem_nhds base, uniform]
    with W root exclusions
  exact ⟨hε, distinct, positive, root, exclusions⟩

/-- The selected pair retains its actual oriented strictly incoming
collision; it was not excluded together with the other pairs. -/
theorem extendedOneCollisionChronologyDomain_selectedPrecollisional
    {d N : ℕ} {ε T : ℝ} {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (domain : Z ∈ extendedOneCollisionChronologyDomain ε T i j) :
    PrecollisionalAtNormal ε (oneCollisionIncomingFlight ε i j Z 1 i)
      (oneCollisionIncomingFlight ε i j Z 1 j) (oneCollisionNormal ε i j Z) ∧
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) < 0 := by
  simpa only [oneCollisionIncomingFlight, configurationFreeTransport, one_mul] using
    oneCollisionDomain_precollisional domain.1 i j Z domain.2.2.2.1

end Boltzmann.HardSphere
