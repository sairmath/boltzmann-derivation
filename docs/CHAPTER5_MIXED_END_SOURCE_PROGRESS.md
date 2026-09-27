# Chapter 5: mixed C/O end transport and actual source weights

This batch extends the C-only operator and source-step results from
[the preceding batch](CHAPTER5_GEOMETRIC_SOURCE_CUT_PROGRESS.md) to mixed
C/O molecules, using each piece's actual supplied complete O-deletion.
The original source class domain and its weights are retained.

[AllODeletionEndDecoration](../Boltzmann/Molecule/AllODeletionEndDecoration.lean)
transports every step of that supplied deletion through free end retagging.
It keeps the same deletion site, actual atom/edge/port/line/link maps,
physical layers and legal splice cases. The bottom and top end maps still
read the same edge identities, and the actual unordered initial-link
endpoint pairs commute. Induction retains the exact terminal line map of
the entire chain. This does not add a fixed-end splice constructor or
assert deletion existence for a molecule without a supplied chain.

[Definition322MixedEndDecoration](../Boltzmann/HardSphere/Definition322MixedEndDecoration.lean)
uses this chain transport and geometric governing invariance on its actual
terminal C-molecule. The selected mixed trajectory agrees pointwise,
including exceptional fallback inputs. The original mixed named reduction
support, signed/unsigned raw-fiber operators, and complete original
(3.11)--(3.12) integrals agree. Their own Q input, every initial-link
boundary, birth shear, actual root/nonroot carrier, volume and epsilon
factor are preserved. Pointwise comparison here uses the transported
chain; it does not assume that independently selected terminal targets
have pointwise equal exceptional dynamics.

[Section5GeometricMixedSourceWeight](../Boltzmann/HardSphere/Section5GeometricMixedSourceWeight.lean)
reuses the preceding batch's original marked input and literal initial
forest without changing their definitions. It supplies the actual mixed
source step and full nested source evaluation, with every piece's supplied
complete deletion. Free retagging and chain transport preserve this entire
evaluation at every prefix. The physical-label input identity and true
root/nonroot product chart also prove source-step naturality for arbitrary
actual deletions on two physically isomorphic molecules. Applying this
to the retagged cut/source isomorphism gives equality of the ORIGINAL
mixed cut and ORIGINAL source step on the same literal current-H roots.
One root conull set precedes all original one-particle and previous-H
functions. Both sides' complete deletions and the inherited-label kernel
remain explicit; marking inclusion and root equality are derived.

There is no C-only or consumed-free premise in these mixed source results.
The integral equalities have their original analytic meaning: real
integrals are Bochner-totalized when nonintegrable, and the unsigned
(3.12) integral permits infinity. No general rootwise integrability,
nonzero weight, physical source recurrence or weighted class-sum identity
is inferred from them.

The remaining original (5.87)--(5.88) issue is still the weighted sum over
the actual source-class fiber. A single-step equality with the same prior
function is not yet an equality of independently indexed canonical-cut
and source nested terms; that requires the existing initial-forest and
interface identifications together with propagation of prior AE equality.
Even after term comparison, equal weights of different source classes
cannot be discarded. Their total fiber contribution or a justified
original source convention is required. This batch imposes no new quotient,
coefficient, fullness restriction or zero-contribution premise and does not
claim Proposition 3.25 is closed.

All three modules pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false`, and default resources:

| Module | Evidence | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| AllODeletionEndDecoration | ch5-all-o-end02 | 17.173 | 5d278e7ad1ddb60f8bd61e660a4c0592ab9d8354d0d0e2a7c19262e13e3b0428 |
| Definition322MixedEndDecoration | ch5-mixed-end02 | 22.262 | 402b9ece655eda7ab35c9add526fb3236b78d33e26125bbd4303b56d69d27a78 |
| Section5GeometricMixedSourceWeight | ch5-mixed-source01 | 28.708 | 40f599d60eda004fc81bb1bb573087cf7dd731f62c96866ab54da7a12deb80eb |

All 17 public declarations are registered exactly once. The combined
`ch5-mixed-end-source-axioms01` audit passes in 23.614 seconds, with only
`propext`, `Classical.choice` and `Quot.sound` for every declaration.
Documentation links pass (944 files, 6863 local links), and
`git diff --check` passes. There are no new axioms, `sorry`, resource
increases or linter suppressions. Frozen sources and receipts are in
`tmp/CHAPTER5_MIXED_END_SOURCE_BATCH`; full-project verification and
publication remain with the integration reviewer.
