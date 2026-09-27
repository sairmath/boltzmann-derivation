# Chapter 5: end decorations and actual weights

The original source domain in (5.87) has not been restricted. Definitions
3.1--3.3 distinguish free and fixed ends, while the regular families in
Definition 3.20(1) and Definition 5.7(3) do not impose fullness. The
`Definition55FullPhysicalOneLayerCMolecule` condition means that its particle
label set is `[N]`, not that its ends are all free. The existing coherent
consumed-free class equivalence therefore does not, by itself, reindex the
original weighted source.

The shortest faithful route is to determine the actual source weights on
end-decorated representatives before applying a structural cut/glue
bijection. A zero-weight argument would need a proof for the actual selected
geometric flow. A many-to-one reindexing would need the sum over every source
class in a fiber, rather than discarding decorations or changing the source
quotient.

This batch addresses that prerequisite:

- [EndpointDecorationReduction](../Boltzmann/Molecule/EndpointDecorationReduction.lean)
  constructs reduction transport when admissible free ends are fixed, and
  reverse transport when their original decorations are restored. The same
  actual maximal segments, physical occurrences, event clocks and particle
  labels are retained. It also supplies completed prefix reduction transport.
- [Definition317EndDecoration](../Boltzmann/Molecule/Definition317EndDecoration.lean)
  transports the complete geometric relative prefix in both directions when
  all ambient ends are freed. The reverse map restores precisely the
  candidate ends inherited from fixed ambient ends, using the actual
  retained-edge equivalence. Edges created by cutting crossing bonds remain
  free. This yields equality of the genuine history-dependent governing
  Boolean at every query, history and particle pair.
- [Definition322EndDecoration](../Boltzmann/HardSphere/Definition322EndDecoration.lean)
  applies that equality to the existing selected geometric dynamics of a
  C-molecule with its genuine self O-deletion. The selected trajectory,
  original named reduction support, signed/unsigned raw-fiber operators,
  complete input Q and signed/unsigned associated integrals agree with their
  free-end retagged versions. It keeps every initial link's boundary
  convention, start time, shear, root/nonroot coordinate and epsilon power.

The operator statements concern the original all-particle flow and
input of Definitions 3.22--3.23. Those definitions have no separate
fixed-end phase parameter. They are not identities between Definition
7.3's free-edge and fixed-edge integration operators. The input theorem
uses the source's own Q with identical per-link boundary conventions,
not an arbitrary density chosen independently on each representative.

These statements do not identify the decorated molecule classes. Operator
identity does not justify removing duplicate terms from a class sum. Nor do
these results assert that the previously constructed multi-layer fixed-end
sequence has nonzero weight. The original (5.87)--(5.88) still requires its
actual source-fiber multiplicity and support argument, and mixed C/O
redecoration transport remains beyond this batch's operator theorem.

All three source files pass the strict frontend with `--trust=0`,
`warningAsError=true`, `autoImplicit=false`, and default resources:

| Source | Evidence label | Seconds | SHA-256 |
| --- | --- | ---: | --- |
| EndpointDecorationReduction | ch5-endpoint-reduction03 | 30.598 | 95a6824f55246d2e7857cf23434ef0cb33820e4c8f21638aae15946a19993d1a |
| Definition317EndDecoration | ch5-endpoint-prefix02 | 21.038 | bab63d4e19248dfc045a458c91e0cd04c7ea0f798199260fa26091e68f975c4e |
| Definition322EndDecoration | ch5-endpoint-weight02 | 21.555 | 42c4dbab10820321b8869731d12ca871b3fd24d239ab058c0bfa33056e4d9a9c |

Evidence is in `tmp/FRONTEND_REPLAY_AE_TRANSPORT`. Registration uniqueness
passes for all three modules and all 18 public declarations. The local
documentation-link check passes (933 files, 6853 links), as does
`git diff --check`. The audit `ch5-endpoint-axioms01` passes in 23.151 seconds; every one
of the 18 public declarations depends only on `propext`, `Classical.choice`
and `Quot.sound`. There are no new axioms, `sorry` terms, resource increases
or linter suppressions. Full-project verification belongs to the integration review;
this author batch did not run a duplicate full build.
