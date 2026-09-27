# Chapter 5: original early atom identities in arbitrary relative candidates

With the SAME original physical labeling, the event bijection of an arbitrary
genuine relative candidate fixes every original atom strictly below that
candidate's final clipped layer. This goes beyond early-layer coverage and
equal event counts: literal atom identities are proved by finite event-order
induction, not assumed. The final clipped layer and all higher ambient layers
remain outside the conclusion.

[SubmoleculeParentTransport](../Boltzmann/Molecule/SubmoleculeParentTransport.lean)
derives preservation of every original parent bond whose two endpoint atoms
are retained. The ambient bond's unique top and bottom ports make it internal;
the actual port, edge and atom maps then preserve its orientation. No closure
of the arbitrary completed subset is assumed.

[Definition317RelativePrefixEarlyIdentity](../Boltzmann/Molecule/Definition317RelativePrefixEarlyIdentity.lean)
combines that transport with proved full early-layer coverage. Original layer
monotonicity keeps every proper descendant of an early atom in those covered
layers. Its genuine parent path therefore survives, and its candidate clock
is strictly earlier. A finite well-founded induction on the matched actual
physical event clocks then proves literal identity. Earlier descendants are
already fixed by induction. If the source atom were already in the actual
past, the inverse event bijection and the same induction would contradict its
own current event time. Thus the source atom and matched actual atom are both
enabled for the SAME actual strict completed set. Their proved physical pair
identity and the existing uniqueness of an enabled atom for one pair force
them to be the same original atom. Repeated pairs are never collapsed without
this event-order argument.

[Definition317RelativePrefixEarlyClockAE](../Boltzmann/Molecule/Definition317RelativePrefixEarlyClockAE.lean)
puts original retention and exact candidate/original atom-clock identity on
ONE physical-input conull set before ALL actual C-reductions, globally
admissible paths, closed queries and arbitrary full relative candidates. The
candidate uses the whole reduction's own actual physical labeling. The strict
time domain comes from actual physical genericity. No arbitrary candidate
count, event map, readiness, closure or clock identity is a hypothesis.

These results prepare removal of the already fixed early history. They do
not prove equality of the entire completed subset, identity on the final or
higher layers, relative-embedding uniqueness, geometric compatibility under
the unresolved current-layer cut, the full intermediate reverse rule, whole
selected support, equations (5.94)/(5.92), nested integrals, full original
fiber evaluation, or unrestricted original deletion-family existence.

Four public declarations are centrally registered. Strict checks use trust
zero, warnings as errors, autoImplicit false and default resources. Frozen
sources and receipts are in `tmp/CHAPTER5_GEOMETRIC_EARLY_ATOM_IDENTITY_BATCH`.
The integration reviewer owns full-project checking and publication.

| Strict source check | Seconds | Public declarations |
| --- | ---: | ---: |
| `ch5-submolecule-parent-transport01` | 43.278 | 1 |
| `ch5-relative-prefix-early-identity02` | 17.644 | 2 |
| `ch5-relative-prefix-early-clock-ae01` | 23.091 | 1 |

All four public declarations pass the std3-only axiom audit (35.062 seconds), with unique import/declaration/audit registration. Documentation links: 981 files, 6966 local links. `git diff --check`: PASS.
