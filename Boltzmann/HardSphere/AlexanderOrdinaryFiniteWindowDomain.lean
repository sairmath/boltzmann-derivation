module

public import Boltzmann.HardSphere.AlexanderInvariantQuotientResidual
public import Boltzmann.HardSphere.AlexanderOriginalLocalInterval

/-!
# The literal two-sided finite-window domain in the full ordinary quotient

A point belongs precisely when some actual local original trajectory is
defined on an open real interval containing the entire closed window
`[-T,T]`, and its actual incoming initial configuration represents that
point under the existing collision quotient. Initial contacts are allowed.
Neither the target carrier nor the relation is replaced by a free slice.

The existing all-real-time physical core is included by restriction of its
constructed original path. Its independently proved full-quotient density
and residuality therefore transfer to this literal finite-window domain.
These results do not prove openness, a measured-quotient theorem, or smooth
fixed-time flow maps. Those require the separate actual local-flow argument;
none of them is inserted in the definition as a replacement premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

/-- The actual full-quotient existence domain for a closed two-sided
window. A witness satisfies all primitive local original laws on a strictly
larger open interval and has the displayed actual ordinary initial class. -/
def alexanderOrdinaryFiniteWindowDomain
    (d N : ℕ) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    Set (AlexanderCollisionQuotient d N ε hε) :=
  {q | ∃ Γ : ℝ → Boltzmann.Configuration d N, ∃ a b : ℝ,
    a < -(T : ℝ) ∧ (T : ℝ) < b ∧
    OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b ∧
    ∃ z : AlexanderOrdinaryConfiguration d N ε,
      Γ 0 = z.1.1 ∧ alexanderCollisionQuotientMk hε z = q}

/-- Shortening the actual two-sided window retains the same original
trajectory, its source interval and its literal initial representative. -/
theorem alexanderOrdinaryFiniteWindowDomain_antitone
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Antitone (alexanderOrdinaryFiniteWindowDomain d N hε) := by
  intro S T smaller q member
  obtain ⟨Γ, a, b, left, right, original, z, initial, represents⟩ := member
  have smallerReal : (S : ℝ) ≤ (T : ℝ) := smaller
  exact ⟨Γ, a, b, by linarith, by linarith, original, z, initial, represents⟩

/-- Every point of the existing invariant quotient image belongs to
every literal finite-window domain, by its actually constructed all-real
original path. No openness or additional trajectory witness is assumed. -/
theorem alexanderOriginalInvariantQuotientCarrier_subset_ordinaryFiniteWindowDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOriginalInvariantQuotientCarrier d N hε ⊆
      alexanderOrdinaryFiniteWindowDomain d N hε T := by
  rintro q ⟨Z, rfl⟩
  have positiveWindow : -(T : ℝ) - 1 < (T : ℝ) + 1 := by
    have nonnegative := T.property
    linarith
  refine ⟨alexanderOriginalRealTimeTrajectory hε Z, -(T : ℝ) - 1, (T : ℝ) + 1,
    by linarith, by linarith,
    (alexanderOriginalRealTimeTrajectory_spec hε Z).on_openInterval positiveWindow,
    (alexanderInvariantCoreIncomingConfiguration hε Z).1, ?_, rfl⟩
  exact alexanderOriginalRealTimeTrajectory_zero hε Z

/-- The literal two-sided domain is dense in the full existing ordinary
quotient, including collision classes. This uses the independently proved
actual dense core, not a general inference from full measure or residuality. -/
theorem dense_alexanderOrdinaryFiniteWindowDomain
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    Dense (alexanderOrdinaryFiniteWindowDomain d N hε T) :=
  Dense.mono (alexanderOriginalInvariantQuotientCarrier_subset_ordinaryFiniteWindowDomain hε T)
    (dense_alexanderOriginalInvariantQuotientCarrier hd hε)

/-- The same literal two-sided domain is residual in the full ordinary
quotient. This is a category conclusion from the actual residual core,
not a conullness assertion for an unconstructed quotient measure. -/
theorem alexanderOrdinaryFiniteWindowDomain_mem_residual
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    alexanderOrdinaryFiniteWindowDomain d N hε T ∈
      residual (AlexanderCollisionQuotient d N ε hε) :=
  Filter.mem_of_superset (alexanderOriginalInvariantQuotientCarrier_mem_residual hd hε)
    (alexanderOriginalInvariantQuotientCarrier_subset_ordinaryFiniteWindowDomain hε T)

end Boltzmann.HardSphere
