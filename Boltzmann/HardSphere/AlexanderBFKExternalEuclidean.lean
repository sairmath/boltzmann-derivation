module

public import Boltzmann.HardSphere.AlexanderBFKEuclideanFlow
public import Boltzmann.HardSphere.AlexanderFiniteWindowLocalDiffeomorphism
public import Boltzmann.HardSphere.AlexanderFiniteWindowShiftPhysical
public import Boltzmann.HardSphere.AlexanderQuotientBorelFlow
public import Boltzmann.HardSphere.AlexanderQuotientHausdorff

/-!
# External Alexander/BFK conclusions in the finite equal-sphere Euclidean scope

The actual collision quotient is a separated, second-countable smooth
manifold. Its full literal two-sided finite-window original domains are
open, dense, residual and conull, including incoming and disjoint
simultaneous collision classes. Their exact intersection is the unchanged
global physical invariant carrier, now genuinely G-delta and Borel.
The same physical quotient action is jointly continuous on that carrier
and its explicitly stationary-complement extension is a Borel measurable
measure-preserving group for the actual quotient volume.

The imported `exists_alexanderFiniteWindow_localDiffeomorphism` constructs
actual local fixed-time volume-preserving diffeomorphisms inside every
full window, with literal original realization at every source point.
The imported `alexanderFiniteWindowShift` assembles these into one actual
partial diffeomorphism with the WHOLE finite-window source, its precise
physical image, exact quotient-volume preservation and horizon consistency.
The companion `alexanderBFK_euclidean_realTimeFlow_exists` supplies actual
phase-space whole-real-time existence, uniqueness, completed physical
volume preservation and the single whole-line BFK collision bound.
The conditional BFK theorem applies to arbitrary literal nonsimultaneous
original paths without a local-finiteness or AE-membership premise.

These are proved finite equal-mass, equal-diameter, wall-free R^d results.
They do not assert the entire bounded reflecting-domain Alexander thesis,
infinite systems, unequal particles or general semidispersing manifolds.
No Deng internal proposition is a completion requirement or is certified
here. No trajectory, regularity, measure or external theorem certificate
is an input to the source aggregations below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set MeasureTheory
open scoped NNReal Topology

/-- The actual ordinary collision quotient, with its unchanged topology
and constructed matching atlas, has the complete displayed finite-space
separation, countability, local compactness and manifold properties. -/
theorem alexander_finiteEuclidean_quotient_topology
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    letI : ChartedSpace (Boltzmann.Configuration d N)
      (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
    T2Space (AlexanderCollisionQuotient d N ε hε) ∧
    SecondCountableTopology (AlexanderCollisionQuotient d N ε hε) ∧
    LocallyCompactSpace (AlexanderCollisionQuotient d N ε hε) ∧
    IsManifold (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤
      (AlexanderCollisionQuotient d N ε hε) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
    (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  exact ⟨t2Space_alexanderCollisionQuotient hε,
    secondCountableTopology_alexanderCollisionQuotient hε,
    locallyCompactSpace_alexanderCollisionQuotient hε,
    isManifold_alexanderMatchingChartedSpace hε⟩

/-- Every FULL literal finite-window original domain has all four
source properties in the unchanged ordinary quotient. Neither initial
collisions nor disjoint simultaneous ordinary events are removed. -/
theorem alexander_finiteEuclidean_fullWindow_goodDomains
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    IsOpen (alexanderOrdinaryFiniteWindowDomain d N hε T) ∧
    Dense (alexanderOrdinaryFiniteWindowDomain d N hε T) ∧
    alexanderOrdinaryFiniteWindowDomain d N hε T ∈
      residual (AlexanderCollisionQuotient d N ε hε) ∧
    (∀ᵐ q ∂alexanderCollisionQuotientVolume d N hε,
      q ∈ alexanderOrdinaryFiniteWindowDomain d N hε T) :=
  ⟨isOpen_alexanderOrdinaryFiniteWindowDomain hε T,
    dense_alexanderOrdinaryFiniteWindowDomain hd hε T,
    alexanderOrdinaryFiniteWindowDomain_mem_residual hd hε T,
    ae_mem_alexanderOrdinaryFiniteWindowDomain hd hε T⟩

/-- The SAME actual physical quotient core is G-delta, dense, residual
and conull, with a jointly continuous real-time action. The SAME total
representative has exact group laws and preserves the actual Borel
quotient volume. Its stationary complement remains physically uncertified. -/
theorem alexander_finiteEuclidean_globalQuotientFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) :
    IsGδ (alexanderOriginalInvariantQuotientCarrier d N hε) ∧
    Dense (alexanderOriginalInvariantQuotientCarrier d N hε) ∧
    alexanderOriginalInvariantQuotientCarrier d N hε ∈
      residual (AlexanderCollisionQuotient d N ε hε) ∧
    (∀ᵐ q ∂alexanderCollisionQuotientVolume d N hε,
      q ∈ alexanderOriginalInvariantQuotientCarrier d N hε) ∧
    Continuous (fun p : ℝ × alexanderOriginalInvariantQuotientCarrier d N hε =>
      alexanderInvariantQuotientRealTimeEquiv hε p.1 p.2) ∧
    (∀ q : AlexanderCollisionQuotient d N ε hε,
      alexanderCollisionQuotientRealTimeFlow hε 0 q = q) ∧
    (∀ s t : ℝ, ∀ q : AlexanderCollisionQuotient d N ε hε,
      alexanderCollisionQuotientRealTimeFlow hε (s + t) q =
        alexanderCollisionQuotientRealTimeFlow hε t
          (alexanderCollisionQuotientRealTimeFlow hε s q)) ∧
    (∀ t : ℝ, MeasurePreserving (alexanderCollisionQuotientRealTimeFlow hε t)
      (alexanderCollisionQuotientVolume d N hε) (alexanderCollisionQuotientVolume d N hε)) :=
  ⟨isGDelta_alexanderOriginalInvariantQuotientCarrier hε,
    dense_alexanderOriginalInvariantQuotientCarrier hd hε,
    alexanderOriginalInvariantQuotientCarrier_mem_residual hd hε,
    ae_mem_alexanderOriginalInvariantQuotientCarrier hd hε,
    continuous_alexanderInvariantQuotientRealTimeEquiv hε,
    alexanderCollisionQuotientRealTimeFlow_zero hε,
    alexanderCollisionQuotientRealTimeFlow_add hε,
    measurePreserving_alexanderCollisionQuotientRealTimeFlow hd hε⟩

end Boltzmann.HardSphere
