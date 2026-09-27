# Chapter 5: canonical early-cut incidence and physical readers

The actual original early cut and an arbitrary candidate's strict-time cut
now have explicit atom, port and full canonical edge equivalences. They
preserve kinds, port attachments, local sides, induced edge forms and
original physical line owners. The SAME maps read original atom clocks and
every atom-incident local-clock phase, including both boundary edges.
The full edge carrier includes synthetic empty edges on all untouched lines.

[SubmoleculeCutCarriers](../Boltzmann/Molecule/SubmoleculeCutCarriers.lean)
pulls a target atom set back through an existing realization's actual atom
equivalence. It constructs exact cut atom, port and incident-edge
bijections, with explicit inverse maps and commuting incidence readers.
All ports and their multiplicities are retained; no supplied cut alignment
or cardinality argument replaces these maps.

[SubmoleculeCutEdgeForms](../Boltzmann/Molecule/SubmoleculeCutEdgeForms.lean)
proves that cutting the realized target again has exactly the induced form
of cutting the original molecule directly. Internal bonds remain bonds
when both endpoints survive, newly crossing bonds become free, already
cut bonds remain free and inherited non-bonds keep their original status.
The proof uses the actual complete port maps and the original three cases.

[Definition317RelativeAllLineCut](../Boltzmann/Molecule/Definition317RelativeAllLineCut.lean)
uses the candidate's FULL physical line equivalence and its atom-incident
coherence to prove cut-line intersection in both directions. This extends
the incident-edge equivalence to the full retained/synthetic edge sum:
one synthetic empty edge for each original line without a cut atom. Forms,
physical owners and port attachments commute through this constructed map.

[Definition317RelativeEarlyCutIncidence](../Boltzmann/Molecule/Definition317RelativeEarlyCutIncidence.lean)
identifies this literal pullback with the already proved actual strict-past
atom set at cutoff <= final-layer START. The resulting maps compare the
canonical cuts themselves. Exact actual clocks and incident-edge local
phases commute through THESE maps, not independently chosen bijections.
The proof retains the original strict domain, same physical labels and
bounded query; zero is permitted with empty atom and port carriers.

[Section5ActualGeometricEarlyCutIncidence](../Boltzmann/HardSphere/Section5ActualGeometricEarlyCutIncidence.lean)
gives all these maps and readers on ONE original mixed-input conull set,
using ONE fixed genuinely named globally admissible actual C-reader with
the actual initial configuration, count chart and full closed history,
before ALL queries, candidates and allowed cutoffs.

These are canonical incidence and local-clock readers. Synthetic empty
edge incidence is now included; its phase is not inferred here. No
initial-link carrier or endpoint correspondence, complete layer/lifespan
agreement, RawIncidenceIso or MoleculeData isomorphism is claimed. In
particular RawIncidenceIso also requires a link equivalence that the
relative certificate does not provide. Unanchored final-layer identity,
nonempty-history reverse gates, whole selected support, nested integrals
and original full fiber evaluation remain open.

Fourteen public declarations are centrally registered. Strict checks use
trust zero, warnings as errors, autoImplicit false and default resources.
Frozen sources and receipts are in
`tmp/CHAPTER5_GEOMETRIC_EARLY_CUT_INCIDENCE_BATCH`.
Full-project checking and publication belong to the integration reviewer.

| Strict source check | Seconds | Public declarations |
| --- | ---: | ---: |
| `ch5-submolecule-cut-carriers02` | 17.665 | 7 |
| `ch5-submolecule-cut-edge-forms02` | 15.479 | 1 |
| `ch5-relative-all-line-cut02` | 16.086 | 4 |
| `ch5-relative-early-cut-incidence01` | 41.015 | 1 |
| `ch5-actual-geometric-early-cut-incidence01` | 40.742 | 1 |

All fourteen public declarations pass the std3-only axiom audit (18.933 seconds), with unique import/declaration/audit registration. Documentation links: 989 files, 6989 local links. `git diff --check`: PASS.
