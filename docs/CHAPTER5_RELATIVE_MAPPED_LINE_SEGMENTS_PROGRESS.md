# Chapter 5: full candidate line transport and actual per-line event counts

Each derived original retained segment maps to an actual traversal of the
ENTIRE corresponding candidate line. Ordered edge and atom lists are exactly
mapped, including the original boundary edges. The mapped boundaries are
identified with the candidate's actual bottom and top ends. Separately, with
the same original physical labels, the actual event bijection preserves every
original line incidence and hence every per-line strict-past atom count.

[SubmoleculeTraversalTransport](../Boltzmann/Molecule/SubmoleculeTraversalTransport.lean)
maps a retained side incidence through its actual port, atom and edge maps.
An original parent bond between retained atoms is proved internal using
original side-incidence uniqueness, then maps to that SAME target edge with
its two oriented incidences. Every selected original traversal therefore
maps by its actual constructors. Both ordered lists and both nodup
implications are proved. The auxiliary total functions read the genuine
realization on every retained original atom and edge; their defaults outside
those carriers play no geometric role.

[Definition317RelativeMappedLineSegment](../Boltzmann/Molecule/Definition317RelativeMappedLineSegment.lean)
uses the preceding exact original segment and this transport. Every candidate
edge on the occupied line has a real port, derived from its well-formed full
line path. Its unique original retained edge then lies in the original
segment by full relative line-owner reflection and exact original edge
coverage. Thus the mapped edge list exhausts the WHOLE candidate line.
The candidate's certified ends occur in that list; interior edges are bonds,
and nonempty-end arity excludes an end at the opposite boundary. This proves
literal endpoint identities without assuming them. The public conclusion
keeps the original exact atom/edge sets, the actual realization readers,
ordered mapped lists, full candidate edge fiber, all nodup facts and both
candidate endpoint identities together.

[Definition317RelativeActualLineEvents](../Boltzmann/Molecule/Definition317RelativeActualLineEvents.lean)
uses the existing exact physical event bijection on a globally admissible
actual C-trajectory at a bounded query. Equal physical labels decode the
proved endpoint pair equality back to the SAME original unordered line
pair. Original line incidence is therefore preserved and reflected for
each matched event. Restricting that actual bijection proves equal retained
and actual strict-past atom counts separately on every original line. No
per-line count, atom identity, or candidate closure is an input assumption.

The geometric transport is pointwise for every genuine relative candidate.
The event result explicitly uses the SAME labels and global admissibility;
neither is inferred from a bare associated reduction. Per-line counts do not
assert equality of the original atom sets, especially for repeated pairs.
No empty-line or initial-link assignment, phase equality, complete layer-cut
isomorphism, intermediate reverse gate, whole selected support, nested
integral or full original fiber evaluation is claimed.

Six public declarations are centrally registered. Strict checks use trust
zero, warnings as errors, autoImplicit false and default resources. Frozen
sources and receipts are in `tmp/CHAPTER5_RELATIVE_MAPPED_LINE_SEGMENTS_BATCH`.
Full-project checking and publication belong to the integration reviewer.

| Strict source check | Seconds | Public declarations |
| --- | ---: | ---: |
| `ch5-submolecule-traversal-transport01` | 17.755 | 3 |
| `ch5-relative-mapped-line-segment04` | 16.968 | 1 |
| `ch5-relative-actual-line-events02` | 16.986 | 2 |

All six public declarations pass the std3-only axiom audit (45.231 seconds), with unique import/declaration/audit registration. Documentation links: 984 files, 6974 local links. `git diff --check`: PASS.
