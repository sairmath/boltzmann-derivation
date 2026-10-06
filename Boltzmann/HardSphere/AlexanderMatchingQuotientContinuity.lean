module

public import Boltzmann.HardSphere.AlexanderMatchingSectorGluing
public import Boltzmann.HardSphere.AlexanderCollisionQuotientTopology

/-!
# Joint quotient continuity on a genuine matching window

The fixed-side ambient branches are continuous on the root domain, but
are lifted to ordinary configurations only on their own relative closed
sectors. Their actual collision-boundary reflections identify each sector
projection with the literal matching candidate's quotient value. The
finite closed-sector cover therefore proves joint continuity in initial
configuration and actual real observation time.

All coincident roots and both closed observation endpoints are retained.
The target is the existing canonical ordinary collision quotient; no
Hausdorff or Baire assumption, incoming-section homeomorphism, or equality
with a separately constructed original flow is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped Topology

/-- The fixed branch has a continuous lift to the genuine double ordinary
subtype on its own sector. The same lift is not defined on the ambient
window outside that sector. -/
theorem continuous_matchingSectorOrdinaryConfigurationAt {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    Continuous (fun p : matchingClosedSector (d := d) ε T M σ =>
      matchingSectorOrdinaryConfigurationAt hε M σ p.1 p.2) := by
  unfold matchingSectorOrdinaryConfigurationAt
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_matchingFixedSideRealBranch_window ε T M σ).comp continuous_subtype_val

/-- On each relative closed sector, the actual candidate's quotient
evaluation is the projection of the continuous genuine ordinary branch.
The equality is the proved finite physical reflection chain, not equality
of the possibly different incoming and outgoing ambient phase values. -/
theorem continuousOn_matchingCollisionQuotientAt_sector {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (σ : Fin m → Bool) :
    ContinuousOn (fun p : MatchingChronologyWindow (d := d) ε T M =>
      matchingCollisionQuotientAt hε M p.1 p.2)
      (matchingClosedSector ε T M σ) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun p : matchingClosedSector (d := d) ε T M σ =>
    matchingCollisionQuotientAt hε M p.1.1 p.1.2)
  have equal : (fun p : matchingClosedSector (d := d) ε T M σ =>
      matchingCollisionQuotientAt hε M p.1.1 p.1.2) =
      (fun p => alexanderCollisionQuotientMk hε
        (matchingSectorOrdinaryConfigurationAt hε M σ p.1 p.2)) := by
    funext p
    exact (matchingSectorOrdinaryConfigurationAt_quotient hε M σ p.1 p.2).symm
  rw [equal]
  exact (continuous_alexanderCollisionQuotientMk hε).comp
    (continuous_matchingSectorOrdinaryConfigurationAt hε M σ)

/-- Genuine joint continuity of the literal matching candidate in the
full existing collision quotient, on its exact geometric initial-data
domain times the closed real physical horizon. The finite Boolean sector
cover retains all tied roots and all compatible mixed boundary sides. -/
theorem continuous_matchingCollisionQuotientAt {d N m : ℕ} {ε T : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) :
    Continuous (fun p : MatchingChronologyWindow (d := d) ε T M =>
      matchingCollisionQuotientAt hε M p.1 p.2) := by
  exact (locallyFinite_matchingClosedSector ε T M).continuous
    (iUnion_matchingClosedSector ε T M)
    (isClosed_matchingClosedSector ε T M)
    (continuousOn_matchingCollisionQuotientAt_sector hε M)

end Boltzmann.HardSphere
