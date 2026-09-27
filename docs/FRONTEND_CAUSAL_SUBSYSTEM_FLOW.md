# Closed-prefix agreement for an independent causal subsystem

> **Completion audit update (2026-09-27).** The deterministic subsystem comparison in this document is already proved and published. Its common-conull actual component consumer also exists in `Section5CausalAEComponentComparison.lean`; see [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md). Do not rebuild either result because the historical scope paragraph lists AE assembly as future work.

The theorem in [Section4CausalSubsystemFlow.lean](../Boltzmann/HardSphere/Section4CausalSubsystemFlow.lean)
compares independently supplied causal dynamics on an ambient system and an isolated
literal subsystem. It derives equality of their original closed prefixes from the
actual finite collision histories and the absence of actual cross-boundary collisions.

## Result

The theorem compares two independently supplied genuine modified-dynamics
certificates governed by the concrete Section4 causal history rule. One certificate
evolves the ambient particles. The other evolves an embedded subsystem from exactly
the restricted ambient initial configuration, with the same cluster-size reading
and the same Lambda and Gamma thresholds.

Suppose both certificates have finite actual collision histories on the closed
interval ending at query. Suppose every actual ambient collision involving a
retained particle during that interval has its partner in the retained subsystem.
Then the independently evolved local trajectory agrees with the literal coordinate
restriction of the original ambient trajectory throughout the closed interval.

The public theorem is
`Boltzmann.HardSphere.section4Causal_subsystem_prefixEquivalent`, in the new module
`Boltzmann.HardSphere.Section4CausalSubsystemFlow`. Its complete contract is:

```lean
theorem section4Causal_subsystem_prefixEquivalent
    {d N K : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (embedding : Fin K ↪ Fin N)
    (localCertificate : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma)
      (fun particle => initial (embedding particle)))
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (localFinite :
      (collisionTimesUpTo epsilon localCertificate.trajectory query).Finite)
    (isolated : ∀ time ∈ Set.Icc 0 query,
      ∀ (first : Fin K) (other : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time
          (embedding first) other normal →
            other ∈ Set.range embedding) :
    TrajectoryPrefixEquivalent query localCertificate.trajectory
      (fun time particle => source.trajectory time (embedding particle))
```

`TrajectoryPrefixEquivalent` means literal equality at every time at most query.
The conclusion therefore concerns the original trajectories and their original
particle coordinates. It assumes neither a matching event enumeration nor matching
collision counts. The two finite histories are separate actual inputs; the proof
does not derive either from the conclusion before using uniqueness.

## From causal gate locality to trajectory agreement

Write gamma for the ambient trajectory, T for query, and U for its uncut coordinate
restriction to the embedded particles. The auxiliary candidate C_T restricts the
incoming free continuation of gamma's history at T to those same coordinates:

```lean
let U : RawTrajectory d K := fun time particle =>
  source.trajectory time (embedding particle)
let C : RawTrajectory d K := fun time particle =>
  historyFreeContinuation (restrictTrajectory source.trajectory query)
    time (embedding particle)
```

The existing Frontend15 theorem
`section4CausalHistoryGoverning_subsystem_of_isolated` supplies a genuine regularity
witness for C_T. Its closed prefix is exactly U's closed prefix, directly from the
incoming-history continuation reader. No global admissibility of U is required.

At each strictly earlier time s, the proof applies the same Frontend15 theorem at s,
restricting the given finite history and closed isolation window. This gives a regular C_s and
equality of its concrete causal guard with the ambient guard on each embedded pair.
C_T and C_s have the same closed history through s. The public same-carrier history
transport API transfers their causal guard, while literal values at s identify
the incoming precollision geometry. Together these derive the enabled-pair
correspondence between C_T and the original ambient trajectory.

The collision correspondence also needs the actual trajectory geometry. Strictly
before T, the ambient continuation and gamma have the same collision germs.
Embedding restriction preserves an ordered collision. Reflection uses the ambient
admissibility law and its unique two discontinuous particles to recover the same
ambient physical pair and time, with an existential normal that allows a swap.
Combined with source.collision_iff_enabled, these facts prove the candidate's
collision iff law. The caller does not supply that law or an equality of guards.

For the disabled-flight law, suppose a retained ambient particle has an enabled
partner. The source certificate first turns that enabled pair into an actual
collision. The supplied collision isolation then puts the partner in the embedding
range. The enabled-pair correspondence would contradict the candidate particle's
disabledness. Thus source.freeFlight applies at that coordinate.

C_T and U agree on a neighborhood of every s < T. A short private derivative
argument transfers the resulting pointwise free-flight law through that equality,
using the existing Real.toNNReal extension and the derivative within Ici 0.
The pre-existing derivative-transfer and embedding-collision helpers are private;
this module supplies the internal proofs without calling private names from another
module.

Finally, the proof applies
`ModifiedDynamicsCertificate.prefixEquivalent_of_localGoverningLaws` with the
independent localCertificate as its certified source and C_T as its regular
candidate. The local certificate's regular witness uses its own localFinite input.
The candidate's initial equality follows from source.initial and the literal prefix
reader. The derived collision and disabled-flight laws discharge the genuine local
obligations of this existing uniqueness theorem. Composing its conclusion with
C_T's prefix equality to U gives the stated original-trajectory conclusion.

## Endpoints and carrier sizes

Query zero is included: the strict-before obligations are empty and the closed
prefix is the common initial value. An empty local carrier requires no extra
inhabitant; with one particle, the pair obligations are empty while pointwise
disabled flight remains meaningful. No positive-query or nonempty-carrier premise
is added.

An ambient collision exactly at T is allowed. Its incoming state belongs to the
closed prefix. The proof requires no candidate outgoing-germ agreement, collision
law, or governing law at or after T. Public isolation remains a closed-interval
condition. C_T is a regular auxiliary candidate; it is not asserted to be a global
certificate of the uncut causal rule. The existing uniqueness theorem internally
uses its already-proved explicit cutoff rule.

## Paper scope and retained obligations

The paper connection is the trajectory comparison in proof part 1 of
Lemma 5.6 of the locked arXiv:2408.07818v3 source: absence of collisions between a
subset and its complement supports comparison with independently evolved partial
dynamics. The concrete increment here is the finite closed-prefix comparison for
the displayed genuine causal certificates. It does not establish the full
equivalence, reduction or noninteraction directions of Lemma 5.6.

The independent local certificate, its precise initial condition, and both actual
finite histories remain inputs. This theorem does not create that certificate or
a total/measurable dynamics realization. It does not migrate the legacy all-history
truncated-dynamics interface, invoke its semantic oracle, or deduce an all-point
statement from an AE result. No exchange of time and AE quantifiers is involved.
Physical weighted factorization, full equation (5.15), signed Proposition 3.25,
and Chapters 1–7 closure remain separate obligations.

## Implementation and verification

The module has exactly two direct imports: Section4CausalSubsystemGate and
CertifiedFiniteLocalCandidateUniqueness. It adds one public theorem and seven
private theorems, with no other public declarations. The frontend's five-path scope
is the new source and this document plus one entry each in the umbrella, blueprint,
and axiom-audit registries. The proof uses the default budgets, with
`autoImplicit false` and `warningAsError true`.

The first strict Lean run passed with `--trust=0`, `-DwarningAsError=true`, and
`-DautoImplicit=false`, exit code 0 in 36.961163916 seconds, and an empty diagnostic
log. The source remained byte-identical, SHA256
`ee9aeedd6e06dd58f047a98cddb6cc83cc735ef19f6aa5d1badfef3af10cea0f`.
The first public-type and axiom audit passed with the same strict flags, exit code 0
in 15.722604792 seconds. Its complete `@` type has the displayed source and local
certificates, literal restricted initial data, two finite-history premises, and
bounded collision-isolation premise, with the original closed-prefix conclusion.
The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.

These are module-level strict compilation and public audit results. They do not
assert a full repository build, final delivery, ROOT integration, or chapter closure.
