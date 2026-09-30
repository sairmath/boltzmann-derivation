# The genuine initial cumulant with isolated initial gains

Theorem 1 needs the actual initial cumulant estimate before the first
Chapter 5 PAPER step. This increment proves the author-corrected version
of Proposition 5.18 from the original initial distribution. It does not
close the first PAPER startup or the complete Chapter 5 assembly.

The [final producer](../Boltzmann/HardSphere/Section5ActualInitialGainCumulantBound.lean)
bounds the genuine `actualInitialCoherentCumulant` by the original initial
density tensor times the complete corrected forest sum, with coefficient
one. The threshold is uniform for the original subsets below the actual
zero-layer cutoff. Empty and singleton subsets are included. The original
partition normalization, activity, inverse factorials and initial density
remain unchanged. The initial estimate is a conclusion, not a hypothesis.

## Proved route and reuse

- The [forest carrier](../Boltzmann/HardSphere/Equation571InitialGainForest.lean)
  allows isolated vertices and keeps ordinary links as non-loop edges.
  Its [weight](../Boltzmann/HardSphere/Section5InitialGainForestWeight.lean)
  contributes one epsilon-to-upsilon factor per isolate. The actual tensor
  input is [nonnegative and integrable](../Boltzmann/HardSphere/Section5InitialGainForestIntegrable.lean).
- The [original normalized series](../Boltzmann/HardSphere/Section5ActualInitialCumulantLocalSeries.lean)
  and [physical graph identity](../Boltzmann/HardSphere/Section5ActualInitialCumulantLocalGraph.lean)
  retain the signed finite subset sum before taking absolute values.
- The [Penrose bound](../Boltzmann/HardSphere/Section5InitialGainLocalPenroseBound.lean)
  uses the existing all-roots forest backend and signed fiber cancellation.
  For each fixed tail-hit set, the [completion injection](../Boltzmann/HardSphere/Section5InitialGainLocalGraphBound.lean)
  preserves coefficient one and leaves only pairwise separated hit vertices
  as isolates. There is no additional summation over tail-hit sets.
- The existing equation-(5.82) coverage theorem is applied only to those
  isolated vertices. Ordinary selected edges are close and retain their
  original edge factors. The earlier remaining-edge gain is not consumed
  and then multiplied a second time.

The eight new modules pass strict Lean checks and a scoped audit of all
44 public declarations against the standard three axioms. Every unchanged
transitive dependency is pinned to the fixed parent source and reused from
its existing object. No old source belongs to this increment. Independent
integration acceptance and publication are recorded by the coordinator.

## Remaining actual consumers

The first PAPER attachment identity, faithful finite source startup,
complete regular/error whole-source target comparison, and final common
assembly must consume this initial producer. The shared author-approved
gain interfaces and already completed dynamics and integral backends are
reused. Chapter 5 remains open; this increment adds no Chapter 6 or 7 work.
