# Chapter 5: exact events of arbitrary relative geometric candidates

Every full relative geometric candidate now has an exact event comparison
with the actual strict-past collisions of its supplied admissible history.
The comparison applies to arbitrary candidates and their actual incidence
maps. It is not limited to the canonical completed subset, and it does
not assume uniqueness of ambient embeddings or descendant closure.

[Definition317RelativePrefixEvents](../Boltzmann/Molecule/Definition317RelativePrefixEvents.lean)
composes the supplied ambient-to-candidate atom bijection, the candidate's
actual collision correspondence, and the existing literal incoming-free-
continuation occurrence equivalence. The resulting `atomEquivStrictPast`
maps every retained original ambient atom to exactly one actual strict-past
collision, and covers every such collision. It preserves the candidate's
literal event time and intrinsic physical pair. For any regular supplied
history its retained cardinality is exactly the actual strict-past count.
Repeated pairs at distinct times remain distinct events.

[Definition317RelativeActualPrefixEvents](../Boltzmann/Molecule/Definition317RelativeActualPrefixEvents.lean)
constructs the strict-event equivalence for an actual original C-reduction.
At every query at or before its original horizon, composition with the
arbitrary candidate's event equivalence gives `atomEquivActualCompleted`:
its retained ambient atoms correspond to the actual original completed
atoms, with candidate event times equal to the matched original atom
clocks. Their two cardinalities agree. This map is NOT asserted to be the
identity on ambient atoms; equal counts do not imply equal subsets.

[Definition317RelativePrefixPairs](../Boltzmann/Molecule/Definition317RelativePrefixPairs.lean)
derives each occurrence's physical pair from the ORIGINAL retained ambient
atom's bottom ports. Actual collision incidence gives participation;
the C-skeleton singleton reader and full relative port/edge/line maps give
the original particle labels; two-particle collision rigidity gives the
unordered pair. The result keeps the original physical labels and does
not assume a pair-compatibility square.

[Definition317RelativeActualPrefixPairs](../Boltzmann/Molecule/Definition317RelativeActualPrefixPairs.lean)
combines these exact clocks and incidence readers: the matched actual
original atom and the arbitrary candidate's retained ambient atom have
identical physical unordered endpoints through their respective actual
labels. No equality of the two labelings is assumed, and repeated-pair
atoms are not identified merely from the endpoint equality.

These are pointwise event and incidence results. Global admissibility is
explicit for the supplied history used by the existing incoming-free-
continuation theorem; no local-to-global admissibility is inferred. The
actual C-reduction comparison uses its original horizon and literal strict
completed filter, including query zero and the closed endpoint whenever
a candidate exists there.

The missing reverse geometric gate still requires proving that an
arbitrary accepted relative witness and a precollision yield an actual
collision. Event bijections, time agreement, original physical pairs and
cardinality agreement alone do not establish that implication. Whole
selected geometric support, equations (5.94)/(5.92) on their original
whole domain, the full nested integral, complete original fiber evaluation
and unrestricted original deletion-family existence remain separate.

All four modules use strict trust-zero frontend checking, warnings as
errors, autoImplicit false and default resources. All nine public
declarations are registered centrally. Frozen sources and receipts are in
`tmp/CHAPTER5_RELATIVE_PREFIX_EVENTS_BATCH`. The integration reviewer owns
full-project checking and publication.

| Strict check | Seconds |
| --- | ---: |
| `ch5-relative-prefix-events02` | 20.604 |
| `ch5-relative-actual-prefix-events02` | 17.885 |
| `ch5-relative-prefix-pairs01` | 17.903 |
| `ch5-relative-actual-prefix-pairs01` | 31.981 |

The all-public audit `ch5-relative-prefix-events-axioms02` passed in 21.947 seconds; all nine declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. Central registrations are unique.
Documentation validation passed for 977 files and 6955 local links;
`git diff --check` passed. The frozen manifest records matching source
hashes before and after every successful strict frontend check.
