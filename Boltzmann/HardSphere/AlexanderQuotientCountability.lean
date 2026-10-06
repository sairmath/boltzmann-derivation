module

public import Boltzmann.HardSphere.AlexanderMatchingTopologicalCharts
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Countability of the actual ordinary collision quotient

The representative space is the existing ordinary nonoverlap subtype,
not its incoming section. It is open in the closed nonoverlap subtype of
the finite Euclidean configuration space. Consequently it is locally
compact, second countable, and sigma compact. Its genuine continuous
surjective projection makes the full existing quotient sigma compact.

The already constructed matching charts then give second countability,
local compactness and T1 separation on that unchanged quotient topology.
None of these arguments assumes Hausdorff separation or openness of the
quotient projection. All structures below are explicit theorem values;
no global instance selection or topology is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology

/-- The actual ordinary representative carrier is relatively open in the
closed nonoverlap carrier, including all disjoint nongrazing contacts. -/
theorem isOpen_setOf_alexanderOrdinaryNonoverlap
    {d N : ℕ} (ε : ℝ) :
    IsOpen {z : NonoverlapConfiguration d N ε |
      AlexanderOrdinaryCollisionState ε (z : Boltzmann.Configuration d N)} := by
  exact (isOpen_setOf_alexanderOrdinaryCollisionState (d := d) (N := N) ε).preimage
    continuous_subtype_val

/-- The inherited topology on the actual ordinary nonoverlap carrier is
locally compact. Positivity of the diameter is not needed for this fact. -/
theorem locallyCompactSpace_alexanderOrdinaryConfiguration
    {d N : ℕ} (ε : ℝ) :
    LocallyCompactSpace (AlexanderOrdinaryConfiguration d N ε) := by
  letI : LocallyCompactSpace (NonoverlapConfiguration d N ε) :=
    (Boltzmann.isClosed_nonoverlapSet d N ε).locallyCompactSpace
  exact (isOpen_setOf_alexanderOrdinaryNonoverlap (d := d) (N := N) ε).locallyCompactSpace

/-- The actual ordinary nonoverlap carrier is sigma compact, by local
compactness and the second countability of its inherited Euclidean topology. -/
theorem sigmaCompactSpace_alexanderOrdinaryConfiguration
    {d N : ℕ} (ε : ℝ) :
    SigmaCompactSpace (AlexanderOrdinaryConfiguration d N ε) := by
  letI : LocallyCompactSpace (AlexanderOrdinaryConfiguration d N ε) :=
    locallyCompactSpace_alexanderOrdinaryConfiguration ε
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- The full ordinary collision quotient is sigma compact for its actual
coinduced topology. This uses only its continuous surjective projection,
not a separation or open-map assumption about that projection. -/
theorem sigmaCompactSpace_alexanderCollisionQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    SigmaCompactSpace (AlexanderCollisionQuotient d N ε hε) := by
  letI : SigmaCompactSpace (AlexanderOrdinaryConfiguration d N ε) :=
    sigmaCompactSpace_alexanderOrdinaryConfiguration ε
  have covered := isSigmaCompact_range
    (continuous_alexanderCollisionQuotientMk (d := d) (N := N) hε)
  rw [(isQuotientMap_alexanderCollisionQuotientMk hε).surjective.range_eq] at covered
  exact isSigmaCompact_univ_iff.mp covered

/-- The actual matching atlas and actual sigma compact quotient give
second countability on the full ordinary quotient. No Hausdorff premise
or countable-atlas assumption is supplied by the caller. -/
theorem secondCountableTopology_alexanderCollisionQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    SecondCountableTopology (AlexanderCollisionQuotient d N ε hε) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  letI : SigmaCompactSpace (AlexanderCollisionQuotient d N ε hε) :=
    sigmaCompactSpace_alexanderCollisionQuotient hε
  exact ChartedSpace.secondCountable_of_sigmaCompact
    (Boltzmann.Configuration d N) (AlexanderCollisionQuotient d N ε hε)

/-- Genuine matching charts give local compactness of the full quotient,
without assuming that its canonical projection is open or closed. -/
theorem locallyCompactSpace_alexanderCollisionQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    LocallyCompactSpace (AlexanderCollisionQuotient d N ε hε) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  exact ChartedSpace.locallyCompactSpace
    (Boltzmann.Configuration d N) (AlexanderCollisionQuotient d N ε hε)

/-- Genuine matching charts give T1 separation of the full quotient.
Hausdorff separation is a separate assertion, not inferred from charts. -/
theorem t1Space_alexanderCollisionQuotient
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    T1Space (AlexanderCollisionQuotient d N ε hε) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  exact ChartedSpace.t1Space
    (Boltzmann.Configuration d N) (AlexanderCollisionQuotient d N ε hε)

end Boltzmann.HardSphere
