module

public import Boltzmann.HardSphere.AlexanderInvariantQuotientGDelta
public import Boltzmann.HardSphere.AlexanderQuotientRealTimeVolume

/-!
# Borel measurability of the same actual quotient flow

The exact physical invariant quotient carrier is now proved G-delta by
its full finite-window presentation. Its measurable partition with the
complement allows the already proved continuous core action and the
explicit stationary complement to be combined into a Borel measurable
map. No Borel incoming section or arbitrary conull-to-Borel inference is
used. The map itself and its invariant carrier are unchanged.

Together with the independently proved exact physical pushforward-volume
law this upgrades the same representative to ordinary quotient-volume
measure preservation. The earlier explicitly completed result remains
valid. Borel measurability does not certify physical laws on the stationary
null complement or continuity across that complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set MeasureTheory

/-- The SAME real-time quotient representative is Borel measurable,
using the newly derived exact G-delta core and its genuine continuous
action. No regularity of an incoming representative section is assumed. -/
theorem measurable_alexanderCollisionQuotientRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Measurable (alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) hε t) := by
  letI : BorelSpace (AlexanderCollisionQuotient d N ε hε) := borelSpace_alexanderCollisionQuotient hε
  apply measurable_of_restrict_of_restrict_compl
    (measurableSet_alexanderOriginalInvariantQuotientCarrier hε)
  · exact (continuousOn_alexanderCollisionQuotientRealTimeFlow hε t).domRestrict.measurable
  · change Measurable (fun q : ((alexanderOriginalInvariantQuotientCarrier d N hε)ᶜ :
      Set (AlexanderCollisionQuotient d N ε hε)) =>
      alexanderCollisionQuotientRealTimeFlow hε t q.1)
    have stationary : (fun q : ((alexanderOriginalInvariantQuotientCarrier d N hε)ᶜ :
        Set (AlexanderCollisionQuotient d N ε hε)) =>
        alexanderCollisionQuotientRealTimeFlow hε t q.1) =
        (fun q => (q.1 : AlexanderCollisionQuotient d N ε hε)) := by
      funext q
      exact alexanderCollisionQuotientRealTimeFlow_apply_outside hε t q.1 q.property
    rw [stationary]
    exact measurable_subtype_coe

/-- Genuine Borel measurability and the independently proved exact
physical volume transport make the same quotient map measure preserving
already for the uncompleted canonical quotient volume. -/
theorem measurePreserving_alexanderCollisionQuotientRealTimeFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (t : ℝ) :
    MeasurePreserving (alexanderCollisionQuotientRealTimeFlow (d := d) (N := N) hε t)
      (alexanderCollisionQuotientVolume d N hε) (alexanderCollisionQuotientVolume d N hε) :=
  ⟨measurable_alexanderCollisionQuotientRealTimeFlow hε t,
    (aemeasurable_map_alexanderCollisionQuotientRealTimeFlow hd hε t).2⟩

end Boltzmann.HardSphere
