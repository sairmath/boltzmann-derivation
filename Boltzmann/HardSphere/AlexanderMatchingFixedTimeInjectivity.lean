module

public import Boltzmann.HardSphere.AlexanderMatchingOrdinaryState
public import Boltzmann.HardSphere.AlexanderMatchingEndcaps
public import Boltzmann.HardSphere.AlexanderOriginalOpenIntervalBackwardUniqueness

/-!
# Fixed-time injectivity of genuine matching quotient evaluation

At a fixed observation time in the complete closed physical horizon,
the actual matching candidates take strictly incoming ordinary values.
Equality of their genuine quotient projections therefore gives equality
of the full incoming phase configurations by the existing normal form.

The real free endcaps put both complete closed horizons inside actual
open local original intervals. The proved local backward uniqueness then
pulls the common incoming observation value back to time zero, where the
candidates are exactly their supplied initial configurations. No original
trajectory certificate, no-simultaneity, event count or quotient-injectivity
premise is supplied. Disjoint tied collisions and both observation
endpoints remain allowed.

These statements fix the observation time. They do not assert injectivity
on the product of initial states and time, or an open-image/homeomorphism
property for the resulting quotient-valued map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- At any fixed time in the closed horizon, the full actual incoming
matching phase determines the original anchor. Actual endcaps and local
backward uniqueness prove this for both endpoints and tied collisions. -/
theorem injective_matchingRealCandidate_fixedTime
    {d N m : ℕ} {ε T : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (t : Icc (0 : ℝ) T) :
    Function.Injective (fun Z : matchingChronologyDomain (d := d) ε T M =>
      matchingRealCandidate ε M Z.1 t) := by
  intro Z W samePhase
  apply Subtype.ext
  obtain ⟨a, b, _beforeZero, _afterHorizon, firstWindow, firstOriginal⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon Z.property
  obtain ⟨c, e, _beforeZero', _afterHorizon', secondWindow, secondOriginal⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  have zeroInHorizon : (0 : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨le_rfl, Z.property.2.1.le⟩
  have agreement := firstOriginal.eqOn_Icc_of_terminal_eq secondOriginal hε
    (firstWindow zeroInHorizon) (secondWindow zeroInHorizon)
    (firstWindow t.property) (secondWindow t.property) t.property.1 samePhase
  have sameInitial := agreement (x := (0 : ℝ)) ⟨le_rfl, t.property.1⟩
  simpa only [matchingRealCandidate_initial Z.property,
    matchingRealCandidate_initial W.property] using sameInitial

/-- Genuine matching quotient evaluation is injective in its initial
state at every fixed time of the closed physical window. The ordinary
incoming normal form first recovers the actual phase; actual local
backward uniqueness then recovers the literal initial anchor. -/
theorem injective_matchingCollisionQuotientAt_fixedTime
    {d N m : ℕ} {ε T : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (t : Icc (0 : ℝ) T) :
    Function.Injective (fun Z : matchingChronologyDomain (d := d) ε T M =>
      matchingCollisionQuotientAt hε M Z t) := by
  intro Z W sameQuotient
  apply injective_matchingRealCandidate_fixedTime hε M t
  have sameOrdinary : matchingOrdinaryConfigurationAt M Z t =
      matchingOrdinaryConfigurationAt M W t := by
    apply alexanderCollisionQuotientMk_injOn_strictIncoming hε
    · exact matchingChronologyDomain_allActiveContactsStrictIncoming Z.property t.property
    · exact matchingChronologyDomain_allActiveContactsStrictIncoming W.property t.property
    · exact sameQuotient
  exact congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) sameOrdinary

end Boltzmann.HardSphere
