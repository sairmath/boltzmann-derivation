# Pair-subsystem noninteraction implies ambient noninteraction

> **Completion audit update (2026-09-27).** The actual complete-component AE adapter described below as future work is already proved and published in `Section5CausalAEComponentComparison.lean`. The pair noninteraction premise remains explicit; see [current completion and reuse status](CHAPTER45_COMPLETION_AND_REUSE_STATUS.md) for the separate geometric and operator obligations.

[Section5CausalPairSubsystemNoCross.lean](../Boltzmann/HardSphere/Section5CausalPairSubsystemNoCross.lean)
proves the finite-causal-certificate implication from pair subsystem no-cross to
ambient no-cross. Strict source compilation and the full public-type/axiom audit
have passed with default proof budgets.

## Result

The theorem compares a genuine ambient causal dynamics certificate with a family
of independently supplied genuine certificates on every union of two distinct
blocks. A block map assigns every ambient particle exactly one block label.
The pair embeddings describe exactly the two relevant fibers, and each pair
certificate starts from the literal restriction of the original initial state.
All certificates use the same causal reading and thresholds.

Assume that the ambient and pair trajectories each have finite actual collision
histories through the query. Assume that every actual collision in each independent
pair trajectory keeps its two particles in the same original block. Then every
actual ambient collision also keeps its two particles in the same block.

The sole public theorem is
`Boltzmann.HardSphere.section5Causal_noCross_of_pairSubsystems`, with this contract:

```lean
theorem section5Causal_noCross_of_pairSubsystems
    {d N B : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (source : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning reading Lambda Gamma) initial)
    (block : Fin N → Fin B)
    (pairSize : (first second : Fin B) → first ≠ second → ℕ)
    (pairEmbedding : (first second : Fin B) → (different : first ≠ second) →
      Fin (pairSize first second different) ↪ Fin N)
    (pairRange : ∀ (first second : Fin B) (different : first ≠ second)
      (particle : Fin N),
      particle ∈ Set.range (pairEmbedding first second different) ↔
        block particle = first ∨ block particle = second)
    (pairCertificate : (first second : Fin B) → (different : first ≠ second) →
      ModifiedDynamicsCertificate epsilon
        (section4CausalHistoryGoverning reading Lambda Gamma)
        (fun particle => initial (pairEmbedding first second different particle)))
    (query : ℝ≥0)
    (sourceFinite :
      (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (pairFinite : ∀ (first second : Fin B) (different : first ≠ second),
      (collisionTimesUpTo epsilon
        (pairCertificate first second different).trajectory query).Finite)
    (pairNoCross : ∀ (first second : Fin B) (different : first ≠ second)
      (time : ℝ≥0), time ∈ Set.Icc 0 query →
      ∀ (left right : Fin (pairSize first second different)) (normal : Velocity d),
        CollisionAtPair epsilon (pairCertificate first second different).trajectory
          time left right normal →
        block (pairEmbedding first second different left) =
          block (pairEmbedding first second different right)) :
    ∀ (time : ℝ≥0), time ∈ Set.Icc 0 query →
      ∀ (left right : Fin N) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time left right normal →
          block left = block right
```

The pair carriers and certificates depend on a proof that their block labels are
different; no unused diagonal certificate is required. The exact range hypothesis
is a finite-label condition. It does not assume agreement of histories, causal
guards or trajectories, or ambient collision isolation.

## Why a first ambient crossing is impossible

Filter the ambient finite collision schedule to the actual collisions whose block
labels differ. If any crossing exists, this finite set has a least time. Choose an
actual colliding pair at that time and the union of their two blocks.

Before that time, minimality says every actual collision stays within one block.
At the time itself, CollisionAtPair.eq_or_swap says every actual collision has the
same two endpoints up to reversal. Consequently the entire selected two-block union
is isolated from its complement throughout the closed interval up to that time.
This conclusion is derived from the actual events; it is not supplied by the caller.

The causal subsystem gate theorem gives a regular incoming continuation candidate
on that union and equality of its causal guard with the ambient guard. The causal
subsystem flow theorem compares the independently supplied union certificate with
the literal ambient restriction on the closed prefix. The continuation has that
same prefix, so its admissible history and the genuine union history agree.

The actual ambient collision supplies an enabled pair through the source
certificate. The guard equality and the common incoming precollision geometry give
an enabled pair on the continuation. Public history transport passes this enabled
predicate to the genuine union certificate. Its own collision rule then produces
an actual union collision between the two different blocks, contradicting the
pair noninteraction hypothesis.

The endpoint argument uses the genuine causal equations. Closed-prefix equality
alone does not transfer an endpoint collision or its outgoing germ. The uncut raw
restriction is used only as an intermediate prefix; it is never assumed globally
admissible. The regular continuation is not made a global certificate of the
original causal rule.

## Endpoint and carrier scope

The block fibers cover the whole source carrier and are automatically disjoint.
Surjectivity is unnecessary, so empty blocks are allowed. No global nonempty-carrier,
positive-query or dimension hypothesis is added. Zero query and a first crossing
exactly at the final query are covered by the same endpoint argument. No later
collision gap or comparison beyond the supplied horizon is required.

Same-time pair uniqueness is an existing consequence of the actual collision
structure. The proof does not introduce a separate prohibition of simultaneous
collisions. Both finite-history inputs remain actual independent assumptions;
the pair histories are not inferred from the desired ambient conclusion.

## Paper connection and remaining obligations

The result is the first assertion of Lemma 5.6 proof part 3 in the locked original
paper: pairwise noninteraction of independent partial dynamics rules out an ambient
cross-component collision. For a literal single-block embedding, its conclusion
supplies the isolation premise of section4Causal_subsystem_prefixEquivalent.
A genuine single-block certificate and its own finite history are still required
to obtain that block's trajectory comparison.

The existing complete-component carriers can instantiate the block map and exact
pair ranges from their actual cover and disjointness facts. This theorem does not
itself construct that adapter, a dynamics certificate, an AE or measurable dynamics
realization, component reductions, or the partial-to-molecule flow bridge. The
legacy all-history interfaces remain separate; their semantic oracle is not used
to obtain a vacuous conclusion.

Full Lemma 5.6, product identity (5.7), physical weighted factorization, full (5.15),
signed Proposition 3.25 and Chapters 1–7 closure remain separate obligations.
No input-AE statement is promoted to arbitrary output-AE transport or an all-point
identity here.

## Implementation and actual verification

The module imports only `Boltzmann.HardSphere.Section4CausalSubsystemFlow`.
It contains one public theorem, two private theorems and zero global definitions.
The private helpers prove the finite first-cross isolation and recover an actual
local collision at the closed endpoint. `autoImplicit false` and
`warningAsError true` are set, with default proof budgets.

The five production paths are this document, the source, and one corresponding
entry each in `Boltzmann.lean`, `blueprint/lean_decls` and `scripts/AxiomAudit.lean`.

The single actual dependency preflight found a closure of 342 modules, all 342
already accepted, with zero new dependencies and direct kernel readiness true.
No dependency repair, dependency artifact copy or dependency compilation occurred.

The first strict source run exited 0 in 36.110278834 seconds, with an empty log
and identical source hashes before and after. The 273-line source SHA256 is
`ca5aa50341e2bd88b125ef3dd5de9118a71468eb1ea0f9c4fb4638478d5eccd0`.
The first public-type/axiom audit exited 0 in 16.179297792 seconds. Its complete
printed type retains the registered dependent carriers and hypotheses, with no
extra public parameters. Its only axioms are `propext`, `Classical.choice` and
`Quot.sound`. Both runs used `--trust=0 -DwarningAsError=true -DautoImplicit=false`.

These receipts establish the source compilation and public audit. Final independent
source/document review, static checks, commit and evidence freeze are separate
steps. This document makes no full-repository-build, ROOT-integration, publication
or chapter-closure claim.
