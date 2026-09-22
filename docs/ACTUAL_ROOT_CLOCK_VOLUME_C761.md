# Actual rooted clock and projected-domain volumes (C761)

## Locked source and direct proof

Authority: arXiv:2408.07818v3, printed pages90--92, equations(9.86)
and(9.91)--(9.95). Locked PDF SHA256:
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.

Let T be the actual reflexive descendants of the original root, N=|T|,
and C_T the product of the original descendant counts over T.
The strict clock domain keeps every original parent inequality and the
same real interval(a,b). Immediate child descendant sets partition T
minus the root. Under actual parent acyclicity and at-most-one-parent,
these sets are disjoint; their counts and denominator products split
exactly. No binary branching assumption or new tree encoding is used.

The native clock domain lives on the descendant subtype, not on the full
tuple with unconstrained outside coordinates. Its restriction equivalence
with the existing full-clock predicate is proved. Finite-coordinate
Tonelli gives the actual root integral of child volumes. A proved
disjoint-block marginal identity is reusable here and for projections;
neither this identity nor any clock volume is an input hypothesis.
The scalar moment on Ioo(a,b) is proved from polynomial integrability.
Strong induction gives volume(T)=(b-a)^N/C_T, as ENNReal.ofReal.

For an arbitrary omitted set A, the projected set is the literal coordinate
IMAGE of the full-clock domain, with existential original omitted clocks.
It is open because coordinate restriction is open. Its indicator is
integrated only over RETAINED coordinates. This is not the original
indicator integrated over A, which would weight fibers instead of measure
the projected set.

If the root is retained, the same original full witness puts its clock in
Ioo(a,b), and child projections have that clock as upper endpoint. Root
Tonelli gives an upper bound by the integral of child projected volumes.
If the root is omitted, only the child-volume product remains; no omitted
clock is integrated or fixed. Finite descending-factorial monotonicity
proves the exact factorial comparison(9.94), also for any finite child
family. The two induction cases prove
projectedVolume <= (b-a)^(N-k)/C_T * N!/(N-k)!,
where k=|T intersect A|, with exact original natural counts and real ratios.

Value-preserving finite-coordinate equivalences then connect both
formulas to the ORIGINAL strict associated one-layer domain and its
literal projection when T is all original atoms. Their Lebesgue scaling
is proved to be one, and the original layer endpoints have exact width
tau. Equal endpoints, leaves, unary branches and empty retained carriers
are included. Empty images are not replaced by nonempty zero-dimensional
domains.

## Scope and next dependency

These are ordinary real clock-volume theorems on actual rooted one-layer
carriers, not arbitrary source measures. The generic descendant results
retain acyclicity and at-most-one-parent; the original-domain endpoints
add literal all-descendants and single-layer premises. Nothing asserts
their realization for every arbitrary molecule.

The paper's upside-down blocks, general forest decomposition, recollision
removal, multi-layer assembly, Proposition9.9, native singular/physical
Delta identification and the genuine Section6 estimates remain separate.
There is no full Proposition9.8 or independent first-eight closure claim.
First-five/newBFK/external12--15/Fable proof ownership is unchanged.

## Batch verification

Twelve modules1958lines/37public12private;22 intended paths;
4923imports10650internal edges/32131blueprint29979audit.
All twelve current scratch sources passed actual strict compilation.
Successful rows are reused even when a later sibling failed. ROOT repaired
only explicit subtype/family/scalar elaboration, a deprecated tactic and
redundant tactics; the projected induction replaces costly automatic
positivity with direct nonnegativity proofs and keeps a finite heartbeat
budget. No formulas or premises were weakened.

C761 production completed with actual exit zero: build 106.162s and all fourteen
actual-path strict checks 217.650s (twelve modules, umbrella and axiom audit).
The single ROOT receipt check passed; strict-results SHA256
`6a0f6e34499e34a3605acd985980dc99cb1fa157f4c6f4ad2a8dc6f2a4af19fb`.
Sources and registries remain frozen. One unchanged full `scripts/verify.sh`
is next; no C761 commit or push is claimed before that gate completes.

[Exact source manifest](ACTUAL_ROOT_CLOCK_VOLUME_C761_SHA256.txt) and
[complete import/status-only transport](ACTUAL_ROOT_CLOCK_VOLUME_C761_TRANSPORT.json)
freeze the full source, declaration headers, contexts and proof bytes.
The accelerated workflow uses one production batch and one unchanged full
verification before a meaningful push, without repeated per-lemma QA.

Predecessor C760 was actually pushed at
e90c12aa863fe5dbe22db495b93a1cf42c1a6263, tree
94e117fa388a519717b5161db40b6d2c7579b225. Production80130actual0:
build76.302s/all9strict154.957s; full59093actual0/113.127s, log
77421186111dba7c1b992fccab6748a10b73882e34dbb30af4d0c60e9ced3ace.
Finalizer31056actual0 safely fast-forwarded MAIN, pushed and read back the
exact remote tip. Protected MAIN work-split and worker branches were
preserved. No separate repeated independent final QA is claimed.
