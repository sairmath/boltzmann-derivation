# Molecule finite-combinatorics scope

> **Definition 3.17 author correction (2026-09-28).** The earlier printed-band
> and clipped-layer descriptions in this historical scope record are superseded:
> positive queries use the unique `n >= 1` with `(n-1)*tau < t <= n*tau`,
> candidate atoms inherit their original local layers exactly, and zero time
> remains a separate repository convention. Event windows themselves remain
> closed. The corrected source migration and verification status are recorded
> in [the current correction note](AUTHOR_317_LAYER_CORRECTION_PROGRESS.md);
> earlier validation receipts apply only to their original source versions.

Status: source semantics frozen; finite incidence identities, edge forms,
oriented particle-line paths, line-end bijections, parent reachability,
physical layer/root data, initial links, finite particle-line labelings, and
the basic full/C-molecule classifications are implemented. The maximal
ov-segment partition and Definition 3.13's component and recollision-number
foundation are also implemented, including exact maximal oriented path/class
equivalence, component-preserving path representatives, and Remark 3.14's
nonnegativity theorem. Definition 3.19's four connectivity predicates are
implemented over the induced bond components. Definition 3.10 has a certified
one-step deletion relation and its exact reverse creation relation. Complete
O-deletion is constructed on its exact splice domain: no fixed end is incident
to an O-atom. On well-formed data this condition is necessary and sufficient
for the existing certified all-O-deletion relation. Full molecules satisfy it;
fixed ends at C-atoms remain allowed. Section 2.6 records this domain and its
proved normalization and cluster-transport interfaces.
Definition 3.20's five molecule classes are implemented as exact
representative predicates and Definition-3.3 quotients over edge-identity
multigraph layer structures.
The current Definition 3.17 interface tests the literal incoming closed
history against complete geometric C-prefix witnesses. It retains induced
atom/edge/port incidence, every physical line, exact original local layers,
the corrected positive ceiling band, and the separate empty prefix at zero.
Acceptance and rejection are exact geometric conditions. Arbitrary input
histories are not required to be descendant closed. The actual geometric
prescription is constructed by the existing Alexander theorem; its collision
law and uniqueness hold on one original initial conull set before all layer
widths and query times. No relative-reduction oracle is supplied.
Definitions 3.22--3.23 now also have an interface using this same constructed
geometric trajectory: the original mixed reduction indicator, raw preimage
sum, O-atom sign, literal Q, and root/nonroot integrals. Supported fibers are
finite and their real series are absolutely summable. The signed integral
does not assert integrability at every root; the unsigned ENNReal integral
retains infinity. Equation (3.9)'s printed boundary overlap is retained.
The older time-blind replay and conditional oracle APIs remain separate
interfaces, not premises of this chapter-local construction.
Proposition 3.25's equations (3.14)-(3.20) are implemented as a single exact
specification over the five Definition-3.20 quotient families, with all
existence, finiteness, oracle, and integer-interpretation dependencies kept
explicit. Definition 8.1(3)'s atom-incidence sub-molecule core is implemented;
the source does not determine its empty-line, initial-link, or layer-data
completion. Definition 5.14's root-descent predicate and Remark 5.15's
Definition-3.19 reformulation are implemented exactly.

This note fixes the finite combinatorial content of molecules in
arXiv:2408.07818v3. Page references are printed page numbers in the source
file `../paper/2408.07818v3.pdf` relative to the independent project root.
Section 1 records literal paper content. Section 2 records source gaps and
facts that must not be silently inferred. Section 3 proposes a conservative
Lean representation. Project choices in Section 3 do not replace the paper
definitions.

The trajectory-side meaning of collisions, overlaps, and topological
reduction is recorded separately in `docs/TRAJECTORY_SCOPE.md`.

## 1. Frozen paper content

### 1.1 Source locations and notation

The principal sources are:

- Definition 1.6(6), printed pages 14-15: summation over equivalence classes;
- the overview in Section 2.1.1, printed pages 15-16;
- Definition 3.1 and Figure 3, printed pages 25-26;
- Definitions 3.2-3.3 and Remark 3.4, printed pages 26-27;
- Definitions 3.5-3.6, printed page 27;
- Definition 3.8, Figure 5, and Remark 3.9, printed page 28;
- Definition 3.10, printed pages 28-29, and Figure 6 on page 29;
- Definitions 3.11-3.13, Remark 3.14, and Figure 7, printed page 29;
- Definition 3.17 and its footnote, printed page 30;
- Figure 8 and Definition 3.18, equations (3.5)-(3.6), printed page 31;
- Definition 3.19, printed page 31, and Figure 9, printed page 32;
- Definition 3.20 and Remark 3.21, printed pages 31-32;
- Definition 3.22, equations (3.8)-(3.10), printed pages 32-33;
- Definition 3.23 and Remark 3.24, equations (3.11)-(3.13), printed page 33;
- Proposition 3.25, equations (3.14)-(3.20), printed page 34;
- Definition 5.14 and Remark 5.15, printed page 49;
- Definition 8.1(3), printed pages 67-68;
- Table 3 in Appendix B, printed page 189.

The paper writes a layered molecule as

```text
M = (calM, E, P, L).
```

It then overloads `M` for both the whole molecule and its atom set `calM`.
This document writes `Atom(M)` when that overload would be ambiguous. It
writes `ell_lo` and `ell_hi` for the paper's underlined and overlined layer
bounds.

### 1.2 Atom and layer data

**Source:** Definition 3.1(1a), printed page 25, and Figure 3.

`calM` is the set of atoms. Every atom has exactly one kind:

```text
C-atom  collision atom, drawn as an open circle;
O-atom  overlap atom, drawn as a filled circle.
```

Every atom `n` has a unique integer layer

```text
layer(n) in [ell_lo : ell_hi].
```

The atom subset in layer `k` is

```text
M_k := {n in Atom(M) : layer(n) = k}.
```

`ell_hi` is the highest layer and `ell_lo` is the lowest layer. Figure 3
places higher layer numbers above lower layer numbers. Its bottom layer
`M_1` lies between physical times `0` and `tau`, while `M_2` lies between
`tau` and `2*tau`.

Atoms in the same layer may still be related as parent and child: the layer
compatibility condition below is non-strict.

### 1.3 Edge forms, local sides, and ends

**Source:** Definition 3.1(1b)-(1c), printed pages 25-26; Figure 3; Table 3,
printed page 189.

`E` is a set of edge identities. Every edge is exactly one of:

1. a bond between two atoms;
2. an end emanating from one atom;
3. an empty end involving no atom.

At every atom incident to an edge, that incidence is classified as top or
bottom. The classification is local to the atom, not merely a property of an
unoriented endpoint pair. Figure 3 draws top incidences above an atom and
bottom incidences below it.

Every nonempty end is either free or fixed. Figure 3 marks a fixed end with an
`x`, so fixed ends are genuinely permitted in a general molecule. Definition
3.2, printed page 26, calls a molecule full exactly when it has no fixed end.

An empty end:

- has no incident atom;
- is always free;
- counts as both a top end and a bottom end;
- is itself viewed as a particle line.

Table 3 gives the physical meanings:

```text
top edge       post-collisional configuration;
bottom edge    pre-collisional configuration;
bond or end    a linear piece between consecutive events, or a first/last piece;
empty end      a trajectory with no collision and no overlap.
```

If a bond is bottom at `n` and top at `n'`, Definition 3.1(1c) calls `n` the
parent of `n'` and `n'` the child of `n`. Thus the parent is the later/higher
event in the physical orientation.

The paper uses a set of edge identities, not a set of unordered atom pairs.
Definition 3.1 contains no axiom saying that two atoms have at most one bond
between them. Distinct bond identities with the same endpoints must therefore
remain representable. Atomic valence counts edge incidences, not distinct
neighboring atoms.

### 1.4 Particle lines and seriality

**Source:** Definition 3.1(2), printed page 26; Figure 3; Figure 8, printed
page 31; Table 3, printed page 189.

`P` is a collection of paths. Each path:

1. starts from a bottom end at an atom;
2. repeatedly follows a bond to a parent;
3. ends at a top end at another atom.

Each such chain is a particle line. Every edge belongs to exactly one particle
line. An empty end is a one-edge particle line by convention. Every particle
line has exactly one bottom end and exactly one top end. For an empty line,
the same empty edge counts in both roles.

A top edge and a bottom edge at an atom are serial exactly when they belong to
the same particle line. Seriality records which incoming strand continues as
which outgoing strand. It is not adjacency in the underlying atom graph.

Table 3 identifies a particle line with the full trajectory of one physical
particle and identifies serial edges with pieces of that same particle's
trajectory. Figure 3 reinforces this with one color per particle line. Figure
8 shows that the line identities determine which pair of particles a C-atom
allows to collide. Consequently, line ownership and local serial pairing are
mathematical data, not drawing decoration.

### 1.5 Start layer, finish layer, lifespan, and roots

**Sources:** Definition 3.1(2), printed page 26; Definition 3.3, printed page
26; the overview on page 16; Table 3, printed page 189.

Every particle line `p` has

```text
startLayer(p)  = ell_1[p] in [ell_lo : ell_hi],
finishLayer(p) = ell_2[p] in [ell_lo : ell_hi + 1].
```

The unique bottom and top ends permit the equivalent notations `ell_1[e]`
and `ell_2[e]`. The integer interval

```text
[ell_1[p] : ell_2[p]]
```

is called the lifespan. If atom `n` belongs to line `p`, Definition 3.1(5c)
requires

```text
ell_1[p] <= layer(n) <= ell_2[p].
```

The overview says that a non-sentinel start layer records the physical time
`(ell_1[p]-1)*tau` at which the particle starts participating, and a
non-sentinel finish layer records the last layer of participation.

The value `ell_hi+1` is special. Definition 3.3 calls `p` a root particle
line exactly when

```text
ell_2[p] = ell_hi + 1.
```

It denotes a line that penetrates the top boundary at physical time
`ell_hi*tau`. It is a sentinel, not an additional atom layer and not the
physical time `(ell_hi+1)*tau`. Table 3 explicitly says that the lifespan's
physical time layers exclude this sentinel. Figure 3 has

```text
ell_hi = 2,
ell_2[p_1] = 3 = ell_hi+1,
```

and draws `p_1` through the `2*tau` boundary.

Definition 3.3 sets

```text
p(M)       := all particle lines,
r(M)       := root particle lines,
(p\r)(M)   := p(M) \ r(M).
```

### 1.6 Initial links

**Source:** Definition 3.1(3), printed page 26; Figure 3; Table 3, printed
page 189.

`L` is a collection of pairs `(e,e')` of bottom ends with

```text
ell_1[e] = ell_1[e'] = 1,
```

provided `ell_lo = 1`. Since every particle line has a unique bottom end, the
same data may be viewed as pairs of particle lines whose start layer is `1`.
Each pair is an initial link. Figure 3 draws one as a dashed line. Table 3 says
an initial link represents initial closeness governed by an initial cumulant.

Definition 3.1 does not say that initial links form a matching, that a bottom
end occurs in at most one link, or that the base initial-link graph is a
forest. Definition 3.20 later imposes a forest condition only on the special
molecule classes used there. Those later restrictions must not be installed
as invariants of every molecule.

The pair is unordered: the factor indexed by `(e_1,e_2) in L` in equation
(3.9) is symmetric in its endpoints, and later graph constructions treat
`L` extensionally as an edge set. Distinct stored link identities must
therefore represent distinct unordered pairs; otherwise both the product over
`L` and `|L|` would be spuriously multiplied. Bare Definition 3.1 does not
state `e != e'`, so diagonal pairs remain representable until a later forest
or loopless-graph predicate excludes them.

Definition 3.22(2), equation (3.9), assigns one factor to each initial link
and takes their product. Its exponent is the real number

```text
upsilon = 3^(-d-1).
```

The PDF prints the value `1` under `distance <= epsilon` and the value
`epsilon^upsilon` under `distance >= epsilon`. Both displayed conditions hold
at equality. This source fact must be retained explicitly; it does not justify
silently replacing either inequality by a strict one.

### 1.7 Ov-segments

**Source:** Definition 3.1(4), printed page 26; Definition 3.8 and Figure 5,
printed page 28; Table 3, printed page 189.

An ov-segment is a path between two atoms or ends such that:

- it is contained in one particle line;
- every intermediate atom is an O-atom;
- the possible endpoint atoms need not be O-atoms.

It is maximal when it is not contained in another ov-segment. Every edge
belongs to exactly one maximal ov-segment. Every bond is itself an ov-segment,
although it need not be maximal.

Table 3 interprets an ov-segment as a linear trajectory piece with possible
overlaps in between. Definition 3.8 uses a bijection from maximal ov-segments
to maximal linear trajectory pieces. Therefore a representation must be able
to recover maximal ov-segments from line ownership and O-atom traversal.

The implemented foundational slice derives `OSerialNext` from serial passage
through an O-atom and defines `SameMaximalOvSegment` as the equivalence closure
of its symmetric form. Its finite equivalence classes are proved to be
nonempty, pairwise disjoint, exhaustive over all edge identities, and unique
for each edge. The sole edge of an empty line is proved to form a singleton
class. The source-facing `OvSegment` is a nonempty nodup oriented edge list;
every bond has a singleton instance, and every represented path is proved to
lie in the generated class of its first edge.

The converse is now proved from `LinePathWellFormed`: every generated class
has a maximal oriented representative, and an oriented ov-segment is maximal
exactly when its edge finset is the generated class of its first edge. The
certified bottom-to-top orientation makes `OSerialNext` acyclic, so two nodup
oriented segments with the same edge finset are equal. Consequently
`maximalOrientedOvSegmentEquiv` is an actual equivalence between literal
maximal oriented paths and finite maximal edge classes. The proof also
supplies first/last edge non-extension lemmas and preserves the singleton
empty-line convention. This equivalence is the bridge used by Definition
3.8's trajectory-piece bijection.

### 1.8 Global molecule invariants

**Source:** Definition 3.1(5), printed page 26.

The tuple `(calM,E,P,L)` must satisfy all three printed requirements:

1. Every atom has exactly two top edge incidences and exactly two bottom edge
   incidences.
2. Starting from any atom `n`, iterating parents can never return to `n`, and
   iterating children can never return to `n`.
3. If `n` is parent of `n'`, then

   ```text
   layer(n) >= layer(n').
   ```

   If `n` belongs to particle line `p`, then

   ```text
   ell_1[p] <= layer(n) <= ell_2[p].
   ```

The second item forbids directed parent cycles. It does not forbid undirected
cycles: those cycles are exactly what the recollision number is designed to
count. The third item permits parent-child bonds within one layer.

The paper speaks of sets, collections, diagrams, and their cardinalities
rather than explicitly inserting the word "finite" into Definition 3.1. All
subsequent cardinality formulas and molecule sums treat these objects as
finite. The finite Lean representation makes this pervasive finiteness
convention explicit.

### 1.9 Labels and equivalence classes

**Sources:** Definition 3.3, printed page 26; Remark 3.4, printed pages 26-27;
Definition 1.6(6), printed pages 14-15.

A labeled molecule assigns a natural-number label to each particle line.
Two labeled molecules with the same molecule structure but different full
labelings are regarded as different labeled molecules.

For two labeled molecules with the same number of layers, Definition 3.3 sets

```text
M ~ M' iff they have the same molecule structure
           and the same labels on root particle lines.
```

The equivalence class `[M]` is obtained by relabeling non-root particle lines.
Remark 3.4 says equivalently that `[M]` is determined by an unlabeled molecule
and a fixed labeling of its root particle lines. Sections 4-5 retain labeled
molecules and sum over these classes. Sections 6-15 suppress non-root labels,
while root labels are still retained when needed.

Definition 1.6(6) gives a separate convention for a sum over an arbitrary
equivalence relation. If `Fun` is constant on classes, evaluate it on any
representative. Otherwise the notation means the class average

```text
sum_[x] (1 / |[x]|) * sum_(x' in [x]) Fun(x').
```

The paper says the non-constant case occurs only in Proposition 5.12 and its
proof. Thus quotient lifting and orbit averaging are distinct operations in
Lean.

The sentence assigning natural labels does not explicitly print an
injectivity condition. The surrounding use treats labels as distinct physical
particle identifiers and treats relabeling classes as finite. This implicit
point is recorded in Section 2 rather than silently added to the literal
definition.

### 1.10 Descendants, ancestors, and the strict order

**Source:** Definition 3.5, printed page 27.

If `n` is obtained from `n'` by repeatedly taking parents, then `n` is an
ancestor of `n'`, and `n'` is a descendant of `n`. The paper writes

```text
S_n  descendants of n, including n;
Z_n  ancestors of n, including n.
```

The strict atom order is

```text
n' prec n iff n' != n and n' is a descendant of n.
```

In particular, every child is strictly below its parent in this order. For an
atom subset `A`, a lowest atom is a minimal element under `prec`, equivalently
an atom with no strict descendant in `A`. Highest atoms are maximal elements.
Neither need be unique.

The heading of Definition 3.5(2) mentions atoms and edges, but the displayed
definition in that item defines the order between atoms. No separate edge
order is specified there, so the base formalization must not invent one under
that citation.

### 1.11 Distinguished edge sets and cardinalities

**Source:** Definition 3.6, printed page 27.

The paper defines

```text
E_*       := bonds and free ends, excluding fixed ends;
E_end     := all ends;
E_end^-   := bottom ends;
E_end^+   := top ends.
```

Every empty end belongs to both `E_end^-` and `E_end^+`. Since it is free, it
also belongs to `E_*`. The bottom-end set and the top-end set are each in
bijection with `p(M)`. The bijections use the unique bottom and top end of each
particle line; an empty line maps to its single edge in both bijections.

The cardinality notation is

```text
|M|         number of atoms;
|M|_O       number of O-atoms;
|M|_p       number of particle lines;
|M|_r       number of root particle lines;
|M|_(p\r)   number of non-root particle lines.
```

These subscripts are not interchangeable. In particular, equation (4.2)
elsewhere in the paper uses the unsubscripted atom count, while several
cluster bounds use `|M|_p`.

### 1.12 Creating and deleting an O-atom

**Source:** Definition 3.10, printed pages 28-29, and Figure 6 on page 29.

Let `o` be an O-atom with four incident edge identities `e_1,...,e_4`. The
serial pairs are

```text
(e_1,e_3) and (e_2,e_4).
```

Write `n_i` for the other atom reached by `e_i`. To delete `o`, the paper:

1. removes `o` and all four `e_i`;
2. adds a new edge `e'_1` connecting `n_1` to `n_3` along the first serial
   strand;
3. adds a new edge `e'_2` connecting `n_2` to `n_4` along the second serial
   strand;
4. preserves the top/bottom assignments inherited from the two old
   incidences.

If an `n_i` is absent because `e_i` is a free end at `o`, the corresponding
replacement is a free end at the remaining atom rather than a bond. Figure 6
says each `n_i` may be a C-atom, an O-atom, or absent.

Creation reverses this operation: remove the two selected edges, insert a new
O-atom and four incident edges, preserve the inherited top/bottom assignments,
and declare the two serial pairs shown above. The paper also calls this
joining the two selected edges by `o`.

Definition 3.10 explicitly says that particle lines and ov-segments are not
broken by either operation. Thus the two strands pass through an O-atom
without being swapped. Merely contracting or subdividing an unoriented graph
edge is not an adequate description.

### 1.13 Clusters and the auxiliary cluster graph

**Source:** Definition 3.11 and Figure 7, printed page 29; Definition 3.12 on
the same page.

Delete every O-atom as in Definition 3.10, leaving a molecule with no O-atoms
but possibly retaining atom-free edges and particle lines. The connected
components `(M_1,...,M_k)` of the resulting molecule are the clusters of the
original molecule. Definition 3.12 calls a molecule with only C-atoms a
C-molecule and states that clusters are C-molecules.

The certified realization of this deletion construction uses the exact domain
in Section 2.6. The existing cluster equivalences preserve edge and particle-line
identities through each certified deletion; the construction does not require
an additional external existence assumption on that domain.

An O-atom `o` joins clusters `M_j` and `M_j'` when the two particle lines at
`o` connect to C-atoms in those respective clusters. The auxiliary cluster
graph has:

```text
vertices  the clusters M_j;
edges     one edge for each O-atom that joins two clusters.
```

The phrase "for each O-atom" makes the O-atom identity part of the graph edge
data. Definition 3.11 does not impose a forest or simple-graph condition on a
general cluster graph. It also does not print `M_j != M_j'`, so a faithful base
representation must retain a possible loop endpoint until a later theorem
rules it out. Definition 3.20 later requires the cluster graph of certain
layers to be a forest; that is a downstream predicate, not a molecule
invariant.

Figure 7 shows three C-clusters and two O-atoms, one joining `M_1` to `M_2`
and one joining `M_1` to `M_3`.

### 1.14 Recollision number

**Source:** Definition 3.13 and Remark 3.14, printed page 29; the circuit-rank
description in Section 1.3.5, printed page 10.

For an atom subset `A subseteq Atom(M)`, let:

```text
#bond(A)  number of bond identities whose two atom endpoints lie in A;
#comp(A)  number of connected components of the atom-bond graph induced by A.
```

Then the exact printed formula is

```text
rho(A) = #bond(A) - |A| + #comp(A).
```

Ends, including empty ends, do not contribute to `#bond(A)`. Isolated atoms
do contribute components. Distinct parallel bond identities must be counted
separately.

The paper calls `A` recollisional, equivalently cyclic, exactly when
`rho(A) > 0`. Remark 3.14 says that `rho(A)` is the circuit rank, equals the
number of independent cycles, is nonnegative for every `A`, and is zero on a
forest.

This arithmetic is over ordinary integers before using nonnegativity. A direct
Lean `Nat` transcription

```text
(#bond(A) - |A|) + #comp(A)
```

is wrong because truncated natural subtraction changes the value. For one
isolated vertex it evaluates to `1`, while the paper's circuit rank is `0`.
The faithful natural-number form is

```text
rho(A) = #bond(A) + #comp(A) - |A|,
```

together with a proof that `|A| <= #bond(A) + #comp(A)`, or equivalently an
integer-valued definition followed by a nonnegativity theorem.

The implementation follows the latter route. It retains bond identities in
`bondsWithin`, proves the finite multigraph inequality
`|A| <= #bond(A) + #comp(A)` by a rooted spanning-forest injection, and then
derives `recollisionNumber_nonneg`. Parallel bonds and loops contribute to the
bond count, while connectivity is computed in the underlying induced simple
graph. No parent-acyclicity hypothesis is needed for this graph-theoretic
inequality.

### 1.15 Particle lines occurring in and crossing a layer

**Source:** Definition 3.18, printed page 31, equations (3.5)-(3.6); Figure 3,
printed page 25; Figure 9, printed page 32.

For `k in [ell_lo : ell_hi]`, Definition 3.18 sets

```text
p(M_k) := {p : ell_1[p] <= k <= ell_2[p]},                       (3.5)

r(M_k) := {p : ell_1[p] <= k < k+1 <= ell_2[p]}.                 (3.6)
```

The first is the set of particle lines occurring in layer `k`. The second is
the set crossing into layer `k`, and its elements are called the root
particles of that layer. The paper defines

```text
|M_k|_p := |p(M_k)|,
|M_k|_r := |r(M_k)|,
```

and analogous cardinalities following Definition 3.6.

Figure 3 gives

```text
r(M_2) = {p_1},
r(M_1) = {p_1,p_2,p_3}.
```

Figure 9 emphasizes that different sets `r(M_k)` may share particle lines and
that `r(M_k) subseteq p(M_k)`. These are lifespan predicates, not sets of
edges selected by color or by an arbitrary graph traversal. From the printed
formulas one obtains the exact identity

```text
r(M_ell_hi) = r(M).
```

### 1.16 Connectivity via an atom set

**Source:** Definition 3.19, printed page 31.

For particle lines `p_1,p_2` and an atom subset `A`:

- `p_1` intersects `A` when some atom belongs both to `p_1` and `A`;
- `p_1` and `p_2` are connected via `A` when they intersect the same
  connected component of `A`;
- `p_1` is connected to a cycle within `A` when it intersects a component of
  `A` containing a cycle;
- `p_1` forms an initial link within `A` when some line `p'_1`, equal to
  `p_1` or connected to it via `A`, has its bottom end in an initial link.

Connectivity here is connectivity of the atom-bond subgraph on `A`. It must
not be replaced by equality of particle-line owners or by connectivity in the
cluster graph.

`RawIncidence.LineIntersectsAtomSet` and `LinesConnectedVia` encode the first
two bullets directly. `connectedComponentAtomsAt` recovers the exact induced
component of a chosen anchor and is proved independent of the anchor inside a
component; `LineConnectedToCycleWithin` tests the recollision number of that
particular component. `MoleculeData.FormsInitialLinkWithin` uses the unique
bottom-end/line bijection and introduces no matching assumption on initial
links.

### 1.17 Sub-molecules

**Source:** Definition 8.1(3), printed pages 67-68.

For an atom subset `M' subseteq M`, the paper regards `M'` as a molecule by
turning every bond between an atom of `M'` and an atom of `M\M'` into a free
end at its retained endpoint. Thus the printed operation determines the
retained atom incidences and the boundary form of every crossing bond.

Definition 8.1(3) does not say how empty particle lines are distributed, how
initial links are restricted, what layer bounds the resulting molecule has,
or how the start and finish layers of its particle-line fragments are chosen.
Definition 8.3 later gives an explicit empty-end allocation for cutting, but
that additional convention is not part of Definition 8.1(3). None of these
unspecified data may be inferred merely from the atom subset.

### 1.18 Proposition 3.25

**Source:** Proposition 3.25, printed page 34, equations (3.14)-(3.20);
equation (1.32), printed page 14.

Proposition 3.25 assumes the equation-(1.7) initial density and states that
suitable truncated correlations, cumulants, error terms, and an approximate
one-particle density can be defined so that all seven displayed relations
hold. Their source-facing ranges and terms are distinct:

- (3.14) is the final-time decomposition for positive `s <= A_L`;
- (3.15) is the subset cumulant expansion for every `ell in [0:L]`,
  positive `s <= A_ell`, and `H subseteq [s]`;
- (3.16) gives the initial value and the signed `T_{Lambda_ell}` recurrence,
  with its `T_{Lambda_ell}^{err}` bound and the factor
  `|log epsilon|^Cstar`;
- (3.17) is the positive-layer cumulant estimate with the exact root-label
  filter `r(M)=H`; the `ell=0` case is delegated to Proposition 5.18;
- (3.18) decomposes `Err=Err1+Err2`, gives `Err(0)=0`, and bounds `Err1` by
  the `F_{Lambda_ell}^{err}` sum with `r(M)=[s]`;
- (3.19) bounds the `L1` norm of `Err2` using the complete exponent
  `-2(d-1)Lambda_ell^2 A_ell`;
- (3.20) sums the individual `L1` norms over
  `F_{Lambda_ell}^{trc.err}` and uses the complete exponent
  `-8(d-1)Lambda_ell` on the preceding-layer error.

The notation `[s]` is one-based. Equation (1.32) sets the real quantity
`A_L=|log epsilon|` while later using `A_ell` as cardinality bounds; it gives
no floor, ceiling, or other integer-rounding convention. A faithful formal
statement must expose that interpretation rather than choose one silently.
The implemented range equivalence
`s <= A_L ↔ (s : Real) <= |log epsilon|` records exactly which natural
particle numbers the printed real bound admits.

### 1.19 Root descent into a particle-line set

**Source:** Definition 5.14 and Remark 5.15, printed page 49.

For a molecule `M` and a subset `H subseteq p(M)`, the notation
`r(M) descends into H` requires every root particle line to belong to a
component containing either another root particle line or a particle line of
`H`. "Another" applies only to the root alternative. A root which itself
belongs to `H` satisfies the second alternative.

Remark 5.15 expands the condition using Definition 3.19: each root is either
connected through the complete molecule to a distinct root, connected through
the complete molecule to a line in `H`, or itself belongs to `H`. This is
ordinary molecule-component connectivity, not connectivity in the auxiliary
cluster graph. Proposition 5.16 later uses the predicate, but it is not part
of Definition 5.14.

## 2. Source boundaries and forbidden inferences

### 2.1 Formal layer convention versus overview wording

Definition 3.8(4), Figure 3, Figure 5, and Table 3 consistently associate
layer `k` with the closed physical interval

```text
[(k-1)*tau, k*tau].
```

The overview bullet on printed page 15 instead says that `M_k` lies between
`k*tau` and `(k+1)*tau`. This is shifted by one relative to Figure 3 and the
formal definition. The Lean paper-facing convention must follow Definition
3.8 and Table 3. The overview sentence should be recorded as an expository
indexing inconsistency, not used to redefine layers.

The `ell_hi+1` finish value is also only a root sentinel. Treating it as a real
layer would create atoms and event times not present in the paper.

Definition 3.1 calls `[ell_1[p]:ell_2[p]]` an interval but does not separately
print `ell_1[p] <= ell_2[p]`. For an atom-bearing line the inequality follows
from Definition 3.1(5c). For an empty line it does not. The source-exact layer
certificate therefore derives ordered endpoints only for lines containing an
atom and leaves empty-line endpoint ordering unconstrained. Any downstream
use that needs ordered endpoints for every line must state that additional
elaboration explicitly.

### 2.2 A simple graph is not faithful

A simple undirected graph on atoms loses at least the following paper data:

- distinct edge identities and therefore possible parallel bonds;
- the bond/end/empty-end distinction;
- free versus fixed ends;
- local top/bottom incidence at each atom;
- the partition of edges into particle-line paths;
- the serial pairing of top and bottom incidences;
- start, finish, and root sentinel data on lines;
- initial links between bottom ends;
- the identity of each O-atom as an edge of the cluster graph.

There is no base axiom in Definition 3.1 excluding parallel bonds. O-deletion
can also produce distinct replacement bonds with the same endpoint pair when
the two serial strands have matching external atoms. A faithful base type must
therefore admit a finite multigraph with edge identities. If a later class of
molecules has no parallel bonds or no repeated ov-connections, that fact must
be a proved predicate for that class.

A simple cluster graph is also unsafe. Two O-atoms joining the same two
clusters are two graph edges. Collapsing them changes the circuit rank: two
parallel edges between two vertices contribute one independent cycle, whereas
one simple edge contributes none. A simple graph would also discard a possible
cluster-loop case that Definition 3.11 does not explicitly exclude.

### 2.3 Bond orientation and self-incidence

The paper defines a parent when a bond is bottom at one atom and top at the
other, and particle lines advance to parents. It does not separately state in
one sentence that every bond has exactly one top and one bottom atom endpoint;
that property is implicit in the path description of `P`. Lean should include
it in the well-formed particle-line certificate and prove that the derived
parent relation matches Definition 3.1(1c).

An oriented self-bond would immediately violate the no-return parent condition.
It should be ruled out by well-formedness, not by replacing edge identities
with unordered pairs and thereby hiding the issue.

### 2.4 Labels

Definition 3.3 does not explicitly say that the natural-number label map is
injective or that its image is `[N]`. The surrounding use identifies labels
with distinct physical particles, uses `N = |M|_p`, and averages over finite
relabeling classes. The conservative Lean representation should use a finite
label type and a bijective or injective labeling, but this is a project
elaboration of the paper's implicit convention. It should be exposed in a
bridge lemma, not quoted as a verbatim clause of Definition 3.3.

Equivalence is relabeling of non-root lines while root labels stay fixed. It
is not permission to forget root labels, atom kinds, edge multiplicity,
particle-line paths, or any other molecule structure.

### 2.5 Initial-link multiplicity and incidence

The implemented model retains a finite link identity type and maps it
injectively to `Sym2 BottomEnd`. This presents an extensional finite set of
unordered pairs while preserving a concrete identity for graph incidence and
later products. It does not require the two endpoints of one pair to be
different. It also does not require the endpoint-incidence relation to be
injective: one bottom end may occur in several distinct links. Proposition
10.1 and Proposition 10.4(8) later explicitly use degree-one and degree-two
initial-link incidence, so a matching invariant would be incorrect.

### 2.6 Exact deletion domain and creation boundary data

Definition 3.10 explicitly handles a missing external atom when an incident
edge is a free end, and Figure 6 states that every displayed external atom
may be absent. The implemented splice relation therefore sends a serial pair
of two free ends to one empty end.

For the surgery specified with bonds and free ends in Definition 3.10, the
source-facing deletion domain is now explicit and proved:

```text
NoFixedEndIncidentToOAtom M
  iff every automatic O-deletion site has admissible splice forms
  iff Nonempty (AllODeletedCMolecule M), assuming M.WellFormed.
```

This is the exact domain of the implemented `OSpliceEdgeForms` and certified
deletion relation. It does not assert that no differently specified operation
could handle a fixed end at an O-atom. The printed definition does not specify
such an extension, so none is silently inserted here. Fixed ends incident only
to C-atoms are permitted; requiring the whole molecule to be full would impose
a stronger condition than the construction needs.

The proof interfaces are in
[ODeletionAdmissibleNormalization.lean](../Boltzmann/Molecule/ODeletionAdmissibleNormalization.lean):

- `noFixedEndIncidentToOAtom_iff_automaticSiteSpliceAdmissible` derives the
  admissibility of every automatically selected site from this local condition;
- `ODeletion.target_noFixedEndIncidentToOAtom` preserves it through each step,
  and `allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom` constructs a
  complete chain by decreasing the number of O-atoms;
- `ODeletion.source_noFixedEndIncidentToOAtom` reflects the condition through
  a step, giving the converse in
  `allODeletedCMolecule_nonempty_iff_noFixedEndIncidentToOAtom`;
- `noFixedEndIncidentToOAtom_of_full` supplies the condition automatically for
  full molecules.

[OCreationDeletedClusters.lean](../Boltzmann/Molecule/OCreationDeletedClusters.lean)
provides `ODeletion.deletedClusterEquiv` and its reverse
`OCreation.deletedClusterEquiv`. The deletion equivalence preserves the exact
cluster carrier at each step of a complete chain, including clusters carried
by atom-free particle lines. Thus the Chapter 3 deletion-domain clarification
is complete on the stated domain.

Creation remains a partial operation: its supplied site fixes two eligible
edges, the new atom layer, and the required well-formedness data. The inverse
relation checks the inherited serial strands and parent acyclicity. The source
does not prescribe a total operation on coincident edges or an arbitrary new
layer, so those unsupported inputs are not assigned invented outputs.

The free/free-to-empty case is the unique result compatible with the particle
line convention and Figure 6. It is formalized as an explicit constructor,
not hidden inside a total creation function.

### 2.7 Empty components and clusters

Deleting O-atoms preserves empty particle lines. Definition 3.11 calls the
connected components of the remaining C-molecule clusters, and later source
uses explicitly allow empty ends as clusters. The exact implementation uses
raw edges modulo the connectivity that survives O-deletion. This retains an
empty-end-only cluster and a C-free serial branch, while providing every edge
and particle line with a total cluster owner. The older C-atom quotient is
retained only as a legacy nonempty-cluster interface.

### 2.8 Same-layer order

Layer monotonicity uses `>=`, so layer values alone do not determine event
order or descendants. The parent reachability relation remains necessary
inside each layer. Sorting atoms only by layer would lose source information.

### 2.9 Overlapping cases in equation (3.9)

The two non-strict conditions printed in equation (3.9) overlap at
`distance = epsilon`, while their displayed values need not agree. The exact
source-facing Lean object is therefore a relation admitting either printed
value at that boundary. A deterministic evaluator may be used only after an
explicit boundary convention is supplied. Off the boundary, the relation is
proved single-valued. This distinction is measure-theoretically negligible in
later integrals only after the relevant boundary-null statement is proved; it
is not a definitional equality.

## 3. Conservative Lean representation proposal

Everything in this section is a project choice and requires a bridge to
Section 1.

### 3.1 Use incidence data with finite identity types

Use separate finite identity types for atoms, edges, particle lines, and
initial links. A schematic core is:

```text
Atom Edge Line Link : finite types
AtomKind            := C | O
Side                := bottom | top
EndStatus           := free | fixed

atomKind   : Atom -> AtomKind
atomLayer  : Atom -> Layer
portEdge   : Port -> Edge
portAtom   : Port -> Atom
portSide   : Port -> Side
edgeForm   : Edge -> bond | end EndStatus | empty
lineOfEdge : Edge -> Line
startLayer finishLayer : Line -> Nat
linkEnds   : Link -> Sym2 BottomEnd
```

`Port` is a finite type of atomic edge incidences. It is necessary because two
different incidences may have the same atom and edge data in a multigraph-like
boundary case, and because valence counts incidences. Empty edges have no
ports. A nonempty end has one port. A bond has two ports. Distinct edges may
have identical atom endpoints.

The implemented incidence layer uses canonical finite identities wrapped by
a phantom `CarrierKind` tag. Thus atom, edge, port, line, and link identities
remain different Lean types even when two carrier counts happen to be equal.

The implemented orientation layer derives each bond's unique bottom and top
ports from `BondOrientationWellFormed`. It then derives the parent and child
atoms from those ports. No endpoint map is duplicated in `RawIncidence`, and
distinct parallel bond identities remain distinct witnesses even though the
derived `Parent` relation is proposition-valued. `ParentAcyclic` supplies
well-founded induction for `Parent`, `Child`, and the strict descendant order.

The implemented layer slice stores assignments in `LayerData` and keeps their
requirements in `LayerData.WellFormed`. `AtomLayer` contains only physical
indices in `[ell_lo, ell_hi]`; `FinishLayer.rootSentinel` is a different type
constructor. The numerical value `ell_hi + 1` is exposed only by the explicit
`FinishLayer.endpointIndex` bridge.

The implemented path certificate distinguishes the singleton empty-line case
from a nonempty bottom-to-top `LineTraversal`. Every traversal step contains
both a local `SerialAt` witness and the actual oriented parent bond, and the
traversed edge finset is required to equal the complete ownership fiber. The
nodup condition and exact fiber equality rule out cycles, branches, and
disconnected extra edges without collapsing parallel edge identities.

`InitialLinkData.WellFormed` requires its `Sym2 BottomEnd` endpoint map to be
injective and requires both incident lines to start at physical layer `1`.
The existence of any link also forces `ell_lo = 1`. Diagonal pairs and shared
endpoints remain permitted at this foundational level; later forest and
degree predicates must state their additional restrictions explicitly.

`MoleculeData` dependently bundles one `RawIncidence`, its `LayerData`, and its
`InitialLinkData`. `MoleculeData.WellFormed` is the integrated certificate for
the currently implemented Definition 3.1 clauses. It combines exact line
paths, both atom-valence clauses, parent acyclicity, the source-exact layer
conditions, and initial-link conditions. The full edge-arity predicate is
proved from these fields rather than stored a second time. The ov-segment
equivalence classes, finite partition, exact maximal oriented-path
equivalence, and endpoint API are derived from the integrated certificate.
This bundle is the current finite-incidence molecule core; reduction and
dynamics realization remain downstream obligations.

`LineLabeling` keeps the paper's physical particle labels separate from the
internal finite `Line` carrier. It is an embedding into a generic ambient
label type; `Exhaustive` is the additional hypothesis needed to identify the
ambient particle count with `|M|_p`. `RootEquivalent` compares two labelings
of one fixed structure pointwise on root lines. For exhaustive representatives
this relation is proved equivalent to relabeling by an ambient permutation
that fixes every assigned root label. Thus the quotient retains the root
assignment, not merely its image set, while all structural molecule data stay
definitionally unchanged.

An alternative dependent `EdgeShape` representation is acceptable if it
retains edge identity and all of the same incidence information. Do not use
`SimpleGraph Atom` as the primary data type.

### 3.2 Well-formedness certificate

Keep raw finite incidence data separate from a `WellFormedMolecule` proof.
The certificate should include at least:

1. each edge has exactly the ports required by its form;
2. every empty edge is free and is simultaneously a top and bottom end;
3. every atom has exactly two top ports and exactly two bottom ports;
4. every edge has exactly one particle-line owner;
5. for every line, the owned edges form one oriented path from a unique bottom
   end to a unique top end;
6. at every atom traversed by a line, that line has one bottom and one top
   incidence, so seriality is equality of line owner;
7. the derived parent relation is acyclic;
8. parent layers are non-increasing toward children;
9. start and finish values lie in the printed ranges, and an atom-bearing
   line has `startLayer <= finishLayer` as a consequence of item 10;
10. every atom on a line lies in that line's lifespan;
11. initial-link identities inject into unordered bottom-end pairs, their
    endpoint lines start at layer `1`, and links are absent unless
    `ell_lo = 1`;
12. all stored atom, edge, line, and link data are finite.

Do not replace item 5 with mere connectedness. A connected degree-two
subgraph could be a cycle rather than the required bottom-to-top path, and it
would not provide the unique ends used throughout the paper.

### 3.3 Derived structural views

Derive, rather than duplicate, the following views from the certified core:

```text
isBond, isEnd, isEmpty, isFree, isFixed
topPortsAt, bottomPortsAt
bottomEndOf : Line -> BottomEnd
topEndOf    : Line -> TopEnd
serialAt
Parent, Child
descendants, ancestors, prec
p(M), r(M), (p\r)(M)
E_*, E_end, E_end^-, E_end^+
maximalOvSegments
```

Prove the two end-line bijections in Definition 3.6. For an empty line, both
bijections return the same underlying empty edge through different subtype
proofs.

Define `Parent n n'` from an actual bond whose port is bottom at `n` and top at
`n'`. Define `prec` as strict descendant reachability. Use the finite acyclic
proof to obtain well-founded induction in the orientation needed by later
cutting algorithms; do not identify `Parent` and `prec`.

### 3.4 Layers and the root sentinel

Represent actual atom layers by the finite interval

```text
Layer := {k : Nat // ell_lo <= k and k <= ell_hi}.
```

Represent finish layers by a separate extended interval ending at
`ell_hi+1`, or by a sum type with a named `rootSentinel` constructor. The sum
type makes it impossible to mistake the sentinel for a physical layer.

Define the paper's physical event interval as

```text
layerInterval(k) := [(k-1)*tau, k*tau].
```

The public bridge to trajectories must use the closed interval. Atom ordering
inside a layer is carried by parent reachability, not by a fabricated numeric
sub-layer.

Define `p(M_k)` and `r(M_k)` directly by equations (3.5)-(3.6). Prove:

```text
r(M_k) subseteq p(M_k),
r(M_ell_hi) = r(M),
```

and permit one line to occur in several layer-root sets as in Figure 9.

### 3.5 Labels, isomorphism, and relabeling quotient

Separate three notions:

1. a raw molecule structure with no particle labels;
2. a fully labeled molecule with distinct finite particle identifiers;
3. a root-labeled equivalence class in which non-root labels are forgotten.

A structure isomorphism must preserve atom kind, atom layer, every edge
identity up to bijection, edge form, local side, free/fixed status, line
ownership, seriality, start/finish data, and initial links. A labeled
isomorphism additionally preserves the relevant labels.

Implement non-root relabeling as an explicit finite permutation action. Then
`[M]` is the orbit while root labels are fixed. For class-invariant functions,
use quotient lifting. For the exceptional non-invariant use in Proposition
5.12, define the finite orbit average from Definition 1.6(6). Do not choose a
canonical representative and silently drop the factor `1/|[M]|`.

Whether carrier renaming is quotiented together with label relabeling affects
automorphism factors. The first implementation should use canonical finite
carriers or a separately audited structure-isomorphism quotient, rather than
mixing the two quotients in one opaque equality relation.

`Molecule/Isomorphism.lean` implements the exact carrier-renaming layer. Its
isomorphisms preserve every raw incidence field, all layer bounds and values,
initial-link endpoint pairs, and the full well-formedness certificate; the
file also proves transport for root labels. It deliberately introduces no
quotient and does not identify carrier isomorphism with Definition 3.3's
non-root relabeling relation. Any implementation of Definition 3.20's `[M]`
must combine these notions explicitly and keep the automorphism accounting
visible.

### 3.6 O-suppression and creation

Define one-step O-deletion as a structure-preserving relation or a partial
function with a certificate. Its result must include explicit maps showing:

- which atom and four edge identities were removed;
- which two replacement edge identities were added;
- which replacement follows each serial pair;
- preservation of local top/bottom sides;
- preservation of particle-line identities and labels;
- preservation of start/finish data and initial links;
- preservation of the represented maximal ov-segments.

For deleting all O-atoms, a canonical construction may suppress every maximal
O-only run along each particle line and replace it by one bond, end, or empty
edge. Prove that this simultaneous suppression agrees with any permitted
sequence of Definition 3.10 deletions and is independent of deletion order.
Do not assume that order independence is automatic.

Creation must take the new atom's layer and all admissibility proofs as
explicit inputs. It must reject a choice that breaks a line path, uses one
edge twice without source justification, violates the four-incidence rule, or
creates a parent cycle. The theorem that creation and deletion are inverse
should state the exact supported boundary hypotheses.

`Molecule/OSurgery.lean` implements this interface as a partial certified
relation. `ODeletionSite` identifies exactly four distinct incident edges and
the two serial particle-line strands. `ODeletion` records the edge quotient,
the retained-carrier equivalences, local sides, edge forms, particle lines,
layers, ends, initial links, and maximal ov-segment preservation. Its splice
relation contains exactly the four Figure-6 cases: bond/bond gives a bond,
bond/free and free/bond give a free nonempty end, and free/free gives an empty
end. It has no constructor for a fixed end at the deleted atom.
`OCreation source target` is
definitionally `ODeletion target source`, so the inverse laws are exact.
Source and target well-formedness are explicit certificate fields; the file
does not yet construct a target from arbitrary admissible source data or prove
independence of a sequence of deletions.

### 3.7 Cluster representation

Construct the exact all-O-deleted cluster carrier before choosing a standalone
C-molecule realization. Raw edge identities are quotiented by connectivity
through C-atoms and O-serial continuation after every O-atom is removed. This
retains atom-bearing C-components, C-free serial branches, and isolated empty
ends in one uniform carrier.

Define the auxiliary cluster graph as an edge-identified multigraph:

```text
ClusterVertex := all exact all-O-deleted edge components
ClusterEdge   := all original O-atom identities
```

The endpoint map records the exact deleted-cluster owners of the two serial
strands. It is total, may be a loop, and may produce parallel edges; never
quotient by endpoint pair.

The predicate that a cluster graph is a forest belongs to downstream molecule
classes such as Definition 3.20, not to `Molecule` itself.

`Molecule/DeletedClusters.lean` implements the source-facing edge quotient,
and `Molecule/DeletedClusterGraph.lean` implements its exact auxiliary
multigraph. `Molecule/Clusters.lean` retains the earlier C-atom-bearing API for
legacy consumers only; it is not the final source carrier for Definitions
3.11, 3.20, or 5.7. The simultaneous exact quotient remains separate from
`Molecule/OSurgery.lean`'s one-step carrier-explicit relation. A canonical
all-O suppression as a full `MoleculeData`, agreement with repeated one-step
deletions, and deletion-order independence remain separate obligations.

### 3.8 Exact recollision arithmetic

Build an undirected finite multigraph on an atom subset `A`, with one graph
edge for every bond identity having both endpoints in `A`. Define

```text
bondCount(A)      : Nat
componentCount(A) : Nat
rhoInt(A) := bondCount(A) - |A| + componentCount(A)              in Int
```

Prove `0 <= rhoInt(A)` and expose

```text
rho(A) : Nat
```

with the coerced equality to the printed formula. Equivalently define
`rho(A) = bondCount(A) + componentCount(A) - |A|` only after proving the
required inequality. The theorem API should include:

- `rho(empty) = 0`;
- `rho` is additive over disjoint connected-component unions;
- for nonempty connected `A`, `rho(A) = #bond(A) - |A| + 1` in integers;
- `rho(A) = 0` iff the induced multigraph is a forest;
- adding a bond within one component increases `rho` by one;
- adding a bond between two components preserves `rho`;
- loops or parallel bonds, when admitted by the incidence structure, are
  counted with their full multigraph circuit-rank contribution.

For two internal bond edges, creating one O-atom removes two bonds and adds
four bonds and one atom. If the operation joins two previously different
components, the component count decreases by one and `rho` is unchanged. If
the selected edges were already in the same component, `rho` increases by
one. State these as derived lemmas with their internal-bond and connectivity
hypotheses; they are not unconditional formulas for free/fixed/empty boundary
cases.

Under the additional hypothesis that every O-atom joins two atom-bearing
C-clusters, the expected decomposition is

```text
rho(full atom-bond multigraph)
  = sum_j rho(C-cluster_j) + rho(auxiliary cluster multigraph).
```

This identity explains why parallel cluster edges and exact O-atom identities
matter. It should be proved from the incidence representation before use, not
taken as part of Definition 3.11.

`Molecule/RecollisionMultigraph.lean` now packages the literal induced raw
bond multigraph and proves that its circuit rank is exactly the existing
Definition-3.13 recollision number. `Molecule/ODeletionCSkeleton.lean` and
`HardSphere/ODeletionExactClusterRecollision.lean` prove that one certified
O-deletion preserves the exact cluster C-skeleton multigraph, including both
endpoint slots. `Molecule/CMoleculeCSkeleton.lean` and
`HardSphere/CMoleculeExactClusterRecollision.lean` identify an exact cluster
inside a C-molecule with the induced raw bond multigraph of its complete
component. Iteration in
`HardSphere/RootedPenroseCreationRecollisionCounts.lean` yields exact
target-cluster/base-component recollision equality and transfers the
`Gamma` bound for every supplied certified creation trace. It introduces no
trace-existence claim and retains loops, parallel bonds, C-atom-free clusters,
and atom-free components.

### 3.9 Per-layer induced structures

When later code needs `M_k` as a molecule rather than only an atom set, define
a reviewed restriction operation:

- retain atoms with layer `k`;
- retain bonds whose two endpoints are retained;
- turn a crossing bond into the appropriate boundary end if the downstream
  definition requires a molecule;
- preserve the relevant line identity and side;
- keep empty/root lines separately as specified by the downstream statement.

For `rho(M_k)`, use only bonds between atoms in `M_k`, exactly as Definition
3.13 requires. Do not count a cross-layer bond as an internal bond. For
`p(M_k)` and `r(M_k)`, use the lifespan formulas instead of inferring the sets
from which restricted edges happen to remain.

### 3.10 Definition 3.20 molecule classes

`Combinatorics/FiniteMultigraph.lean` separates finite vertex and edge
carriers and maps each edge identity to an unordered endpoint pair. Its
connectivity relation forgets edge identity, but its rank and forest predicate
count every loop and parallel edge. A proved injection gives
`V <= E + C`, hence the integer circuit rank `E - V + C` is nonnegative;
rank zero is equivalent to the explicit rooted-forest bijection.

`Molecule/Definition320.lean` supplies the original layer C-skeleton APIs.
The source-facing layer is now `Molecule/ExactDefinition320.lean`: its cluster
carrier is the exact edge quotient after deletion of every O-atom, so
C-empty lines and atom-free branches are not lost. Its layer auxiliary graph
retains literal O-atom identities, including loops and parallel edges, and
the cluster formula `rho = E - V + 1` and forest clauses are proved on the
corresponding restricted multigraphs.

The exact module defines representative predicates for `F_Lambda_ell`,
`F_Lambda_ell^err`, `T_Lambda_ell`, and
`F_Lambda_ell^trc.err`, including clauses (1a)-(1d), both forest conditions,
the top-layer replacements, and equation (3.7), and forms their
Definition-3.3 quotients. The globally fixed `A_ell` used by the single-layer
class is retained explicitly; its root bound follows from the unique root and
`1 <= A_ell`. `Molecule/ExactDefinition320TError.lean` characterizes
`T_Lambda_ell^err` by one certified O-creation from an exact
`T_Lambda_ell` representative and transports every particle-line label along
the exact line equivalence.

`HardSphere/ExactDefinition57Definition320Bridge.lean` constructs the
canonical one-layer carrier equivalences to Definition 5.7. It proves the
cluster, component, bond-graph, particle-count, recollision-count, and forest
translations rather than postulating them. The printed predicates are not
literally identical: Definition 3.20's `T` condition requires no initial
links, while Definition 5.7's `F` condition at one external root does not.
The bridge exposes this condition and proves the exact equivalence after it is
included.

### 3.11 C-molecule reduction specification

`Molecule/CMoleculeReduction.lean` records Remark 3.9 without promoting its
existence assertion to a theorem. A candidate fixes the trajectory, highest
layer, diameter, and layer width, carries a genuine `TopologicalReduction`,
and proves that its molecule contains only C-atoms. Candidate isomorphism uses
the complete carrier-renaming structure, and the file proves that pairwise
isomorphism is equivalent to the quotient being subsingleton.

The public `Remark39CMoleculeReductionClaim` in that legacy module remains
an unproved, stronger whole-data proposition. It preserves initial links,
which Definition 3.8 does not determine, and layer choices at closed grid
ties. It is not the uniqueness assertion used by the current history rule.
Actual canonical collision-word reductions have since been constructed.
`Definition39PhysicalReductionIdentification` proves the unique atom
identification retaining the actual collision clock and the unique maximal
segment identification retaining the whole physical maximal piece. Equal
closed histories also have identical strict chronological event times and
unordered physical collision words. These statements retain collision-free
lines without asserting uniqueness of ambient embeddings or extra links.

### 3.12 Molecule-prescribed governing gate

The current construction is in `Definition317GeometricPrescription` and
`Definition317ActualGeometricDynamics`. Its total history property uses the
incoming free continuation and genuine completed relative geometry, then
tests the original next-atom gate. The Alexander realization is constructed
for that concrete property, with the actual AllO deletion and original
physical coordinates. Its all-query collision iff and unique certified
trajectory are proved on one initial conull set. The following paragraphs
describe the retained legacy oracle interface, not an additional obligation
for this direct construction.

`Molecule/Governing.lean` records Footnote 6 with closed overlapping terminal
bands, a separate exact zero-layer certificate, and the positive-layer
`PrescribedTopologicalReduction`. The printed gate is encoded literally: the
selected reduction must be an ambient atom-submolecule, the two selected lines
meet at a new C-atom, and every proper descendant of that atom is already in
the selected submolecule. Crossing bonds have the free-end form required by
Definition 8.1(3). A finite `AllODeletion` sequence expresses the final
general-molecule paragraph of Definition 3.17.

The Boolean remains conditional on `UniqueCMoleculePrefixReductionOracle`.
`Molecule/GoverningSoundness.lean` defines a strong additional certificate
target intended to identify its selected relative view with the paper's
reduction.
Existence of a globally admissible extension prevents vacuity. For every such
extension, at least one Footnote-6 C-reduction candidate must exist, and every
candidate at the selected layer index must classify to the same view. This is
the desired extension-independence and relative-view uniqueness obligation.
It does not establish that obligation: the underlying collision and overlap
events still inspect an outgoing germ at the terminal time, so two extensions
of the same closed history need not yet be definitionally indistinguishable.

A positive internal classification contains an `AtomSubmoleculeRealization`,
a completion of every target particle line including atom-free lines,
agreement with physical trajectory labels, and the translated ambient atom
layers used by the gate. A positive `outsideAmbient` classification instead
contains the same physical-line evidence and a universal proof that no ambient
atom subset has such a complete realization; Definition 3.17 then correctly
makes the gate false. The zero-layer view is the empty submolecule.

`Definition317ReductionOracleExtensionInvariant` requires this classification
at every terminal time and history, and the conditionally certified C- and
general-molecule prescription predicates conjoin it with the exact Boolean
gate. No inhabitant is constructed. A history-local event reformulation,
finite reconstruction, submolecule and empty-line completion, extension
independence, and uniqueness remain visible proof obligations rather than a
hidden theorem.

### 3.13 Associated transport operators

The current direct interface is
`HardSphere/Definition322323GeometricDynamicsIntegral.lean`.
`geometricAllOTrajectory_eq` identifies its flow pointwise with the constructed
geometric trajectory whose actual collision law is proved. Its mixed support
and signed/unsigned raw sums therefore use that same prescription. Every
supported output fiber is finite by the physical predecessor theorem, giving
absolute summability for every real input without a convergence premise.

`Molecule/AssociatedTransport.lean` implements Definition 3.22(1), equation
(3.8), and equation (3.10). The number of particle coordinates is the exact
particle-line count, transported through a normalized labeling. The duration
is `(ellHi - ellLo + 1) * tau`, and the signed operator contains precisely the
factor `(-1)^|M|_O`. The notation with outer bars is implemented as the
unsigned transport of `1_M * f`, not as an additional pointwise absolute
value.

In this legacy conditional API, the Definition-3.17 oracle context and total
flow realization are supplied as typed inputs.
The real preimage series also carries an explicit fiberwise summability proof.
None of these inputs is replaced by an existence assertion.

`Molecule/AssociatedTopologicalReduction.lean` defines a canonical candidate
for the shifted-reduction predicate. Its certificate
copies Definition 3.8's maximal-piece bijection, collision/overlap
correspondence, side incidence, strict event order, and particle ownership,
but translates physical layer `r` to the local closed window
`[(r-ellLo)*tau,(r-ellLo+1)*tau]` on the exact associated horizon. For
`ellLo=1`, both the horizon and every layer window are proved equal to the
ordinary Definition-3.8 versions. The direct geometric interface uses this
literal elapsed-clock reduction, with the original lowest layer translated
to local layer one in its prefix condition. Its dynamics is constructed
separately as described above, rather than inferred from this certificate's
type alone.

### 3.14 Associated integrals

The direct geometric interface above instantiates these same Q and coordinate
definitions on its actual prescribed operator. Its unsigned integral is an
extended nonnegative integral, and its signed Bochner integral has the usual
totalization outside the integrability domain. Neither finite supported
fibers nor the definition of the integral is claimed to prove integrability
at every fixed root.

`Molecule/AssociatedIntegral.lean` implements equations (3.11)-(3.13). A
proved coordinate equivalence splits the normalized full configuration into
root and non-root particle-line coordinates. The two integrals hold the final
root coordinates fixed, assemble each final non-root configuration, evaluate
the signed or unsigned associated operator, and integrate against the exact
finite product phase-space volume. The prefactor uses the literal integer
power `epsilon^(-(d-1)|M|_(p\r))`.

The input `Q` retains the product over all particle lines, the time
`(ell1[p]-1) * tau`, and the spatial shift
`x'_p + (ell1[p]-ellLo) * tau * v'_p`. The domain proof `1 <= ellLo` prevents
natural-number subtraction from silently saturating. An admissible initial
link factor is a measurable selection from the exact relational semantics of
equation (3.9). The legacy conditional API additionally carries explicit
convergence data for its real fiber sums and Bochner integrals.

### 3.15 Definition 8.1(3) atom-incidence realization

`Molecule/Submolecule.lean` represents the literal atom subset, all ambient
ports based at selected atoms, and all ambient edges meeting those atoms.
`AtomSubmoleculeInducedEdgeForm` has three disjoint cases: an internal bond
remains a bond, a crossing bond becomes a free nonempty end, and a retained
existing non-bond edge keeps its form. The existence-and-uniqueness theorem
proves that these cases determine the form of every retained edge.

`AtomSubmoleculeRealization` then gives carrier equivalences for the selected
atoms, retained incident edges, and retained ports. It preserves atom kind,
edge form, port incidence and side, seriality, and maps each nonempty target
line fragment back to its ambient owner. The certificate intentionally ranges
only over atom-incident target edges. Additional empty target lines, initial
links, layer bounds, and fragment lifespans remain outside it because the
printed definition does not determine them. In particular, no equality of
ambient and target layer bounds is asserted.

`CMoleculeReductionRealizesAtomSubmolecule` packages this core with a genuine
C-molecule reduction candidate. It derives that every selected ambient atom
is a C-atom and that the selected-atom cardinality equals the target atom
count. The current geometric history predicate uses this exact incidence
core together with the physical all-line map and clipped layer conditions.
Actual full, lowest-layer-one reductions also produce complete first-band
and positive-band relative witnesses. Those construction hypotheses are
not hypotheses of the general geometric governing property or its Alexander
dynamics construction.

### 3.16 Proposition 3.25 formula specification

`Molecule/CumulantFormula.lean` uses the literal one-based carrier
`Finset.Icc 1 s` and proves that its reindexing to `Fin s` preserves product
Lebesgue volume. It instantiates all five exact Definition-3.20 quotient
families and proves the singleton root-label property needed for the two
`T`-families.

Every quotient-class integral is supplied for all representatives together
with signed and unsigned representative-independence proofs. The molecule
sums therefore use descended class values rather than an arbitrary chosen
representative. The governing oracle in each representative realization
remains a conditional input in that legacy formula API. The fixed local-clock
`AssociatedTopologicalReduction` records the Definition-3.22 elapsed-time
interpretation. The strong legacy Definition-3.17 soundness target above has no
constructed inhabitant; convergence remains explicit data in this older
formula API. Instantiating the global quotient-class expansion and proving
the existence assertion belong to the original proof in Chapters 4--5,
not to the chapter-local translation of the statement.

`Proposition325Equation314` through `Proposition325Equation320` encode the
seven displayed relations, and `Proposition325Formulae` collects them with
the exact `L1` finiteness domain. `Proposition325InitialLaw` contains only the
printed equation-(1.7) input; the Alexander regularity needed to realize the
original correlation is separate. `Proposition325Parameters` exposes the
exact range semantics of the natural cap in equation (1.32):
`s <= A_L` if and only if `(s : Real) <= |log epsilon|`. This is the floor-cap
characterization without an implicit rounding convention. Explicit finite
enumerations stand in for the not-yet-proved finiteness of the five quotient
types. Consequently `Proposition325Existence` is a named unproved proposition,
not a construction of the Section 4-5 quantities.

### 3.17 Definition 5.14 root descent

`Molecule/RootDescent.lean` represents `H` as a finite subset of the
molecule's own particle-line carrier, so the source inclusion `H subseteq
p(M)` is enforced by typing. `Definition514LinesShareComponent` is equality
or `LinesConnectedVia` the complete atom set. The equality branch is
necessary for an empty particle line, which may meet no atom but still shares
its own component.

`Definition514RootDescendsInto` requires either Definition-3.19 connectivity
to a distinct root or component sharing with a line in `H`.
`definition514RootDescendsInto_iff_remark515` proves the exact three-way
Remark-5.15 formulation. Membership of a root in `H` and monotonicity under
enlarging `H` are proved. No recurrence, cumulant, or Proposition-5.16 claim
is introduced.

### 3.18 Whole-component restriction interface

`Molecule/ComponentRestriction.lean` defines the exact finite carriers of a
restriction to a selected set of complete edge-incidence components. Atoms
are retained through a selected incidence, ports through their owner edge,
edges through their complete-component owner, and particle lines through the
component of their certified bottom end. The line carrier therefore includes
an atom-free one-edge line. An initial link is retained only when both members
of its unordered bottom-end pair lie in selected components.

`ComponentRestrictionRealization` relates an already supplied standalone
target molecule to those source subtypes. It contains equivalences for all
five identity carriers and exact commuting laws for atom kinds, edge forms,
ports, line ownership, layer bounds and assignments, bottom and top ends, and
unordered initial-link endpoints. The derived layer proves incidence,
seriality, parent-bond structure, complete ordered line-traversal transport,
exhaustion of each target line fiber, root-line preservation, and exact
carrier cardinalities.

No target molecule is constructed and no unconditional existence theorem is
stated. The generic interface itself does not transport physical labels.
`HardSphere/RootedPenroseComponentExtraction.lean` adds the exact conditional
boundary needed after equation (5.24): two supplied standalone labeled
molecules, their restriction realizations, label commuting laws, and an
explicit partition saying that every initial link is internal to one side.
It derives equivalences with the selected source components, exact line and
label partitions, retained O-atom counts and signs, and the discarded
C-molecule property. It preserves and reflects intrinsic root-line status but
does not infer that an externally selected label in `[1,s]` already had
intrinsic root status in the creation target.

`HardSphere/SingleLayerRerooting.lean` supplies that separate source step
explicitly: incidence, atom layers, start layers, links, and physical labels
are unchanged, while a line finishes at the root sentinel exactly when its
label belongs to the prescribed finite root set. Missing prescribed labels
are exposed by the exact intersection formula for the new root-label set.
`HardSphere/RootedPenroseRetainedRerooting.lean` proves every label in `[1,s]`
occurs in the retained restriction and therefore derives the literal
Definition-5.7 identity `r(M)=[s]` and an intrinsic root in every retained
component, including an atom-free component. Both modules are conditional on
the supplied trace and restriction realization and passed independent source
audits.

`Molecule/ComponentRestrictionDeletedClusters.lean` completes the exact
post-deletion transport for any such supplied restriction. It constructs
equivalences on complete components, deleted clusters, cluster-line fibers,
C-atoms, and literal maximal-segment bonds, proves lower and upper endpoint
commutation separately, identifies the bond multigraph and recollision rank,
and transports the auxiliary deleted-cluster graph and its forest property.
Loops, parallel bonds, empty-end clusters, C-atom-free clusters, atom-free
lines, and singleton maximal segments remain distinct. The HardSphere bridge
then identifies these generic carriers with the public Definition-5.7 exact
cluster carriers. Combined with rerooting, this proves the full exact regular
or error representative classification for the retained molecule and all
printed bounded-C-molecule clauses for the discarded molecule. A local
equation-(5.26) pair and split-relation witness are constructed from the same
supplied data. A compiled audit subsequently showed that the current
unrestricted global equation-(5.26) boundary is impossible: an initial link
can cross the retained/discarded complete-component partition and then belongs
to neither internal restriction. The physical Sections-5.1--5.2 carrier must
impose `linkCount = 0`, which O-creation and component restriction preserve.
Equation (5.25) therefore uses the installed extensional structural quotient
by isomorphisms preserving every physical label; the Definition-3.3
root-label equivalence remains too coarse for this step.  Exact lower-edge
ancestry for every final O-atom, naturality of the complete deletion edge map,
and selected-forest coherence now prove the paper-facing extensional
equation-(5.25) bijection boundary unconditionally.  The older raw-identity
and trace-witness-preserving structures remain stronger conditional audit
interfaces, while broad equation-(5.26) pair coverage remains false for the
current static carrier.

`HardSphere/RootedPenroseEquation528ComponentSupports.lean` separately
transports the rooted base-component partition through the exact one-based
component enumeration used in Lemma 5.5. The retained and discarded label
sets are literal complements, the full list is a permutation of retained
followed by discarded, and the retained particle-support union is disjoint
from every discarded support supplied by the indexed family. The localized
operator layer uses `S_j o 1_j`, rather than a bare flow. The exact
Definition-5.3 indicator is proved to depend only on the coordinates in
`p(M_j)`, and
`HardSphere/RootedPenroseEquation528TruncatedIndicators.lean` fixes every
local factor to the Definition-5.1 partial-flow form
`S_{p(M_j)}^{Lambda,Gamma}(tau) o 1_{M_j}^{Lambda,Gamma}`.

`HardSphere/ExactPenroseEquation510Middle.lean` separates the certified
equation-(5.10) cluster product from its joined-pair/order middle, while the
joined-pair and order locality modules prove that this middle depends only on
the retained ambient particle support. The full-reduction order schedule is
a sufficient certificate for the paper's literal `1_prec`; the converse or
redundancy of the additional reduction data on the support of the other
factors is still open.

`HardSphere/RootedPenroseEquation528Equation510Bridge.lean` reindexes that
middle by the selected forest, derives the retained support equality, and
proves the conditional regular-family retained regrouping. Its carrier bridge
requires a full singleton `ComponentRestrictionRealization` and transported
physical line labels for every retained and discarded indexed component.
Thus every displayed component in a supplied bridge is physically aligned
with the corresponding exact base component; constructing an inhabitant of
the bridge remains open. The intermediate theorem uses partial-flow factors
only. It neither proves the initial equation-(5.28) equality from
`S_{M_F} o 1_{M_F}` nor covers the error family. The separate
`HardSphere/PartialToMoleculeOperatorBridge.lean` proves the faithful
event-supported Lemma-5.6 equality between one partial-flow localized factor
and its molecule-prescribed counterpart after multiplication by the exact
indicator and under explicit summability for both maps; it does not equate
bare flows. `HardSphere/RootedPenroseEquation528PrescribedBridge.lean` then
lifts this equality to arbitrary ordered component lists. Its final theorem,
`definition510Equation528_regularDefinition317Regrouping`, is specialized
to `definition56Definition317ExtensionInvariantComponentPrescriptionPredicates`
for the supplied Definition-3.17 C-molecule component contexts and proves the
conditional regular regrouping with those localized factors on both the full
and discarded lists. Every such predicate contains the literal governing
equality plus `Definition317ReductionOracleExtensionInvariant`. Since the
retained molecule can contain O-atoms, the same theorem also requires a
`GeneralMoleculePrescriptionContext` and a proof that the retained associated
dynamics satisfies
`definition317ExtensionInvariantGeneralMoleculePrescriptionPredicate`, whose
two conjuncts are the literal general governing equality and the transported
extension-invariance certificate.

`HardSphere/ExactPenroseEquation527.lean` provides the conditional physical
form of equation (5.27). Each possible-overlap source edge is carried into its
standalone component by the exact edge equivalence of a full singleton
component restriction, with edge form and physical line-label ancestry
derived from that restriction. Conditional Definition-5.3 contexts give the
literal factors on simultaneous component support; neutral totalization gives
a total pointwise multiplier, and the `AL(F)` decomposition is proved both
pointwise and as a composition of multiplication operators.

The equation-(5.17) series layer now keeps all three carrier changes exact.
Its source and created domains are the paper-root subtypes, and the proved
extensional equation-(5.25) boundary reindexes the source family to the
paper-root created family.  The latter is extended by zero to the broad
created carrier and pushed to the equation-(5.26) pair carrier.  On the exact
paper-root realized range, every pair term is the unique paper-root created
operator; off that range it is proved equal to zero.  Thus the concrete
equation-(5.17) family has no broad root-marker multiplicity, although the
generic forward-fiber API still sums arbitrary fibers.  The broad pair carrier
splits into disjoint regular/error branches, and each branch is then reindexed
as a retained representative together with its literal discarded-complement
fiber. The discarded particle set is proved equal to
the complement of the retained particle set inside the original `Fin N`
carrier, including the transported physical labels. Its complementary flow
is therefore the Definition-5.1 extended partial flow on that subset, not a
full flow on a relabeled `Fin (card lambda)` carrier.

`HardSphere/ExactPenrosePhysicalEquation517PaperRootSupport.lean` now performs
the retained split on the honest paper-root range itself.  It defines realized
regular and exact-error pair subtypes, their retained images, and their
genuine complement fibers, then proves the source-series regular/error split
and equality of every legacy broad branch or supported complement series with
its realized-support counterpart.  At a broad retained class outside the
corresponding image, the regular complement series and retained actual-error
operator are zero.  This is a support restriction for the concrete source;
the older broad quotient/fiber APIs remain valid generic interfaces.

`HardSphere/ExactPenroseEquation517SubsetLocalEquation56.lean` supplies the
corresponding exact finite carrier algebra. It defines bounded one-layer
C-molecules whose label set is precisely an arbitrary active subset,
unordered component families that cover that subset with
`k <= active.card`, and a duplicate-free family/molecule equivalence. On the
literal retained complement, this is exactly equivalent to the discarded
fiber. A supplied cap-locked subset-local expansion is therefore transported
to the complement boundary by finite reindexing without changing the ambient
configuration type. The expansion still stores its physical blocks,
universal summability, and equation-(5.6) operator identity.

`HardSphere/ExactPenroseEquation517SubsetLocalLemma56.lean` fixes a
one-based indexing of exactly the selected unordered family, formalizes the
two local conditions and the separate almost-everywhere reduction claim, and
constructs both active component-flow products on the original ambient
configuration. Explicit pointwise continuation and partial-to-molecule
bridges imply the trajectory-map factorization in (5.7)--(5.8); the AE field
is not used to assert a pointwise reduction theorem.

`HardSphere/ExactPenroseEquation517SubsetLocalDefinition317.lean` then fixes
every component prescription predicate definitionally to a supplied exact
Definition-3.17 context, with a separate extension-invariant form. No context,
oracle, or certified flow is constructed by this packaging module.
`HardSphere/ExactPenroseEquation517SubsetLocalEmpty.lean` proves identity-map,
universal-summability, and linear-operator results for the empty active flow,
zero-component products, and the full-retained complement.
`HardSphere/ExactPenroseEquation517SubsetLocalEmptyCarrier.lean` constructs
the literal empty one-layer C-molecule and genuine empty unordered/indexed
families. It claims existence, not uniqueness.

`HardSphere/ExactPenroseEquation517ComplementExpansionBoundary.lean` and
`HardSphere/ExactPenroseEquation517ErrorExpansionBoundary.lean` isolate the
remaining localized equation-(5.6) construction as cap-locked finite data.
They prove the regular composition order, build the retained actual-error
operator, and lift finite termwise `O_1` domination to its physical majorant.
`HardSphere/ExactPenroseEquation517ConditionalAssembly.lean` then derives
all pair, branch, and retained summability from source summability and proves
the exact conditional retained-only series identity. Its global `O_1`
corollary deliberately has an additional majorant-summability hypothesis and
is not a restatement of the paper's termwise notation.

`HardSphere/ExactPenrosePhysicalEquation517PaperRootSupportedFactorization.lean`
adds the minimal support-only replacement boundaries.  At each realized
regular retained class, a finite enumeration, discarded blocks, and exact
pair-term factorization produce the supported Penrose-block composition.  At
each realized error retained class, finite discarded blocks and termwise
`O_1` data produce a supported majorant.  A family boundary reindexes the
complete regular pair series to a broad retained family that is zero outside
the realized retained image.  Optional regular and error `FullFlowBridge`
structures carry universal complement-flow summability and the supported
equation-(5.6) identity required to replace the finite supported block by the
paper's full complementary flow.  The module does not construct those bridge
fields, a full equation-(5.6) expansion, positivity, countability, or
permutation-orbit coverage.

The normalized no-link actual-error predicate does not imply that the class
at a particular source and tail count lies in the paper-root realized retained
image.  The downstream module
`HardSphere/Proposition512Equation536PhysicalActualErrorPaperRootSupport.lean`
keeps `Definition538Equation517PhysicalActualErrorHasPaperRootRealizedSupport`
as that explicit source- and `k`-dependent premise; when it fails, the source
actual-error operator is proved zero.  This split keeps the support-only
factorization module independent of equation-(5.38) consumers.

The support-aware equation-(5.37) adapter is now a three-module stack.
`HardSphere/Proposition512Equation537PhysicalPaperRootRealizedSourceTailReindexing.lean`
restricts residual placements to retained classes in the exact realized
regular image and proves an equivalence between realized regular pairs and
the four-level Definition-5.11/subset/placement/realized-complement carrier.
It identifies the existing broad-typed fixed-tail source value with that
support-only series; unsupported broad placements do not enter the carrier.
`HardSphere/Proposition512Equation537PhysicalPaperRootRealizedIntegralReindexing.lean`
then isolates exactly three `L1` fields on this carrier: countability, term
integrability, and integrated-norm summability.  It imposes no analytic
obligation on unsupported broad retained classes.
`HardSphere/Proposition512Equation537PhysicalPaperRootSupportedRegularSourceFactorization.lean`
collapses each realized-complement integral series to the minimal
`supportedFactorizedOperator` and proves the corresponding integrated
broad-source equality over realized placements.  It neither uses a
`FullFlowBridge` nor identifies that operator with the full equation-(5.6)
complementary flow.  Covariance, orbit coverage, normalization, and factorial
collapse remain outside this stack.

The support-aware equation-(5.38) adapter is a four-module stack.
`HardSphere/Proposition512Equation536PhysicalActualErrorPaperRootMajorant.lean`
exposes thirteen core names: the explicit all-tail realized-support and
minimal majorant families, supported `O_1` and tail-marginal bounds, the
zero-extended majorant and its all-tail bounds, and a separate full-flow
family plus sector adapter.  Only the majorant is defined by zero extension;
off-support vanishing of the unchanged source operator is a proved input from
the source migration.  The full-flow family is optional for the minimal
supported conclusions but is required when adapting to the legacy sector API,
where it explicitly carries complement-flow summability and equation (5.6).
`HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootOrbitSupport.lean`
does not prove covariance of realized support: its sole theorem reapplies the
all-tail support family to the concrete permuted representative and its own
source.

The remaining two modules are compatibility assemblies.
`HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootPostL1Assembly.lean`
retains the legacy support-injective physical bridge, while
`HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootPostL1TonelliAssembly.lean`
uses the preferred multi-preimage Tonelli bridge and removes the global
support-injectivity premise.  Both still require explicit fields for realized
support, paper-root majorants, the full-flow family, the relevant physical
bridge, realization-chart equality, tail integrability, and the nonroot
integral-series interchange.  They adapt those inputs to the existing fine
and coarse post-`L1` boundaries; they do not infer paper-root support,
positivity, full-flow or orbit coverage, or final Proposition-5.12 consumer
closure.

Four frozen downstream candidates sharpen this support-aware frontier without
enlarging the physical carrier.  For equation (5.37),
`HardSphere/Proposition512Equation537PhysicalPaperRootRealizedPlacementOrbit.lean`
reindexes the realized placement sum by the restricted subtype of
fixed-carrier permutations whose images actually remain realized.  A complete
`q!` orbit, for `q = |M|_p - s`, is available only through an explicit
boundary whose two fields say
that every permutation stays realized and that the supported permutation map
is faithful.  The normalized orbit average retains the complete, generally
nonconstant numerator.  The sibling
`HardSphere/Proposition512Equation537PhysicalPaperRootRealizedSubsetFactorial.lean`
asks for only one cross-subset aggregate-covariance equality, proves the exact
`1 / n!` times `choose n q` coefficient, and specializes the result to the
support-only factorized placement integral.  It supplies neither
`TermConstant` nor a public coverage or support-transport construction.

For equation (5.38),
`HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedNormalizedTail.lean`
packages exactly three analytic inputs: discarded-tail integrability for the
source and honest zero-extended majorant, strong measurability of the actual
normalized terms, and the zero-extended majorant's `L1` integral--series
boundary.  These derive the actual normalized `Definition538IntegralTsumBoundary`
and its integral--`tsum` identity.  The separate
`HardSphere/Proposition512Equation538PhysicalActualErrorPaperRootZeroExtendedPostL1Adapter.lean`
keeps the legacy support-injective and preferred Tonelli bridges as distinct
public endpoints.  After explicit realized-support and `FullFlow` families
are supplied, both endpoints derive the sector `tail_integrable` and
`nonroot_integral_tsum` fields, eliminating a second tail-integrability
premise.  The matching physical bridge, realizations, and chart remain
explicit.  They do not construct realized support, `FullFlow`, equation
(5.6), positivity, support or orbit coverage, or a final Proposition-5.12
consumer.

Every supplied physical equation-(5.26) split target is now physically
isomorphic to the literal disjoint union of its raw retained and discarded
complete-component restrictions. This closes raw recombination without a
paper-root premise. The paper-root condition separately prevents external
rerooting from losing intrinsic root markers and therefore proves injectivity
of the restricted forward map.  Hence paper-root created classes are
canonically equivalent to the exact range subtype of that map, and the proved
equation-(5.25) equivalence restricts to a paper-root source-to-realized-pair
equivalence. Pair surjectivity and canonical reconstruction for every broad
printed pair remain open, so this is not a broad equation-(5.26) bijection.

The component restrictions and Definition-5.3 contexts for (5.27), the
retained general-molecule and component C-molecule Definition-3.17 contexts
with their reduction oracles, all extension-invariance witnesses, the retained
strengthened-prescription proof, the Lemma-5.6 flow bridge, universal
summability, both Fubini orders, their compatibility with the retained
associated transport, the carrier-bridge inhabitant, the error-family
realization, inhabitants of the minimal supported factorization and `O_1`
boundaries, the three equation-(5.37) support-only `L1` fields, optional
full-flow bridge inhabitants, the equation-(5.38) realized-support and
majorant families, physical bridge, chart, tail-integrability, and nonroot
integral-series inhabitants, downstream consumption of the new adapters,
physical subset-local equation-(5.6) inhabitants,
supported-density transport and support/block specifications, the
Penrose/error block identifications, and error domination remain open as
concrete construction obligations. The conditional retained assembly already
has an exact specialization at `time = tau`.
The certified order event also remains only a sufficient refinement of the
paper's literal `1_prec` condition.

### 3.19 Relationship to the current M0 spike

`Boltzmann/Spikes/MoleculeRepresentation.lean` explicitly says that its
prototype is not yet Definition 3.1. A faithful replacement needs, at minimum,
the edge-form and end data, empty ends, local side incidences, particle-line
paths and seriality, start/finish layers, initial links, root lines, and the
multigraph-based recollision number described above. Its well-founded parent
experiment can be reused only after matching the paper's parent orientation
and deriving it from certified bonds. In particular, the prototype field
`isRoot : Atom -> Prop` has the wrong carrier for Definition 3.3: root status
belongs to particle lines, not atoms.

## 4. Initial implementation order and non-goals

The finite-combinatorics track proceeds in this dependency order:

1. finite incidence identities and edge forms;
2. line-end bijections, followed by the full particle-line path certificate;
3. parent, descendants, layers, lifespans, and roots;
4. ov-segments and exact topological structure isomorphisms;
5. label permutations and root-labeled quotient classes;
6. one-step O-deletion/creation and preservation proofs;
7. canonical all-O suppression, clusters, and the cluster multigraph;
8. integer-safe circuit rank and its exact arithmetic lemmas;
9. per-layer line sets and induced layer structures;
10. bridges to the trajectory definitions and downstream molecule classes.

The following are non-goals for the foundational type:

- representing a molecule as `SimpleGraph Atom`;
- collapsing parallel bond or cluster-edge identities;
- treating empty ends as ordinary atom incidences;
- dropping fixed ends because later dynamics often use full molecules;
- inferring seriality from an arbitrary graph drawing;
- using layer number as the full parent order;
- treating `ell_hi+1` as an atom or event layer;
- assuming initial links form a matching or forest;
- quotienting away root labels;
- using truncated `Nat` subtraction in the printed order for `rho`;
- making O-creation total in cases not specified by Definition 3.10;
- counting cross-layer bonds inside `rho(M_k)`;
- calling empty-line components clusters without an explicit convention.

Any later simplification must be accompanied by a proved equivalence or a
named predicate showing that the relevant paper class satisfies it.

## 5. Current paper-root class-first checkpoint

The regular equation-(5.38) class-first carrier does not enlarge the
paper-root realized range.  For a Definition-5.11 class with
`q = |M|_p - s` and complementary count `k`, its support proposition is
exactly the nonemptiness of the dependent sigma of an admissible subset at
`q + k` and a realized placement over that subset.  A local orbit boundary
is consumed only under that support witness.  The corresponding shifted term
is zero off support; no converse from term vanishing and no universal
coverage assertion is made.

On support, the local boundary uses one coherent realized representative,
cross-subset aggregate covariance, and the complete realized-orbit closure
and faithfulness boundary.  It preserves the full generally nonconstant
Remark-5.13 orbit and displays the paper coefficient as
`(1/q!)(1/k!)` times its permutation sum.  The one new analytic field is
product-norm summability of the zero-extended shifted family.  The ambient
product norm, Fubini interchange, and fixed-source summability are derived;
the resulting class-first endpoint is regular-only.

The sibling equation-(5.39) consumer takes the preferred paper-root Tonelli
actual-error assembly.  It derives the actual orbit, domination by the
unsigned upper orbit, actual-orbit summability, the physical and integrated
equation-(5.39) boundaries, and the conditional equation-(5.33) endpoint.
Its only stored fields are regular-orbit summability, upper-orbit
summability, and the explicit global equation-(5.39) identity.  The latter
is not proved from the physical expansion.  These modules construct no
realized-support coverage, `FullFlow`, equation-(5.6) bridge, positivity,
global equation-(5.39) proof, or final Proposition 5.12 theorem.

## 6. Current paper-root equation-(5.39) closure checkpoint

The source-facing split now reaches the exact regular-plus-actual
decomposition without changing either carrier.  Complete actual-tail
integrability is the difference between the integrable total full-flow source
slice and the support-aware regular tail.  The unchanged actual ambient
series is summable because it is the difference between the complete source
series and the regular ambient series.  Thus the target is the unique root
epsilon factor times the regular zero-extended class-first series plus that
unchanged actual ambient series.  No new boundary or replacement actual
carrier is introduced.

The regular equation-(5.39) bridge remains local to realized support.  Its
chosen realized representative supplies a complete source placement orbit,
and an explicit equivalence identifies that orbit with all nonroot
permutations of the chosen normalized Definition-5.11 representative.  A
separate equality identifies each factorized full-tail placement integral
with the corresponding nonroot physical integral.  Off support, the target
`k`-term is explicitly zero.  Penrose--`tsum`, permutationwise
integral--`tsum`, and flattened summability hypotheses complete the proof
that the regular source is the post-`L1` orbit.  The generally nonconstant
orbit and its `1/q!`, root, and `1/k!` normalizations are unchanged.

The final closure boundary records four facts rather than the whole global
identity: two orbit-summability facts, the regular shifted-source bridge, and
the unchanged actual-ambient-to-actual-orbit bridge.  The equation-(5.39)
consumer is then derived from the exact source split.  In particular, the
actual ambient-to-actual orbit equality is still a visible physical
obligation.  Neither universal realized-support coverage nor `FullFlow` is
constructed.  Locally, the former still requires an admissible realized
placement and stability of the complete permutation orbit; the latter still
requires complementary-flow summability and the supported equation-(5.6)
identity.  No broad adapter, cancellation-based support converse, or orbit
constancy is available.

## 7. Current paper-root support/full-flow and actual class-first checkpoint

`ExactPenrosePhysicalEquation517PaperRootSupportFullFlowFrontier.lean` is
frozen at SHA-256
`c2bb10fa9c6ed155ea9c2104c81b1a8f711cb3d9928ab08b7f02951dc52187c9`
with five public declarations. It does not enlarge the molecule or pair
carrier. Instead, it proves that actual-error realized support is exactly
the existence of a paper-root equation-(5.25) source whose forward pair has
the literal retained coordinate. Above one fixed realized retained class,
its coverage proposition is equivalent to every broad complement pair lying
in the paper-root forward range. Only from that local coverage and an
already supplied broad equation-(5.6) boundary does it construct the
paper-root majorant and `FullFlow` bridge. It supplies no coverage theorem,
global forward surjectivity, equation-(5.6) inhabitant, or unconditional
`FullFlow`.

`Proposition512Equation538PhysicalPaperRootActualErrorClassFirst.lean` is
frozen at SHA-256
`557a19b8b0a91187489ba1f9104a61fa06435a0db341d36fd3d3ba195b093772`
with twelve public declarations and projections. Its actual-only fixed-tail
boundary records countability, literal-term integrability, and integrated
norm summability. Its one-field subset-covariance boundary is conditional on
the representative-independent physical support of the Definition-5.11
class; a genuine retained placement itself implies this support, so every
placement fiber of an unsupported class is empty. This is why the proof
needs no broad covariance premise.

The actual class-first boundary consists only of the fixed-tail integration
family, the support-conditional covariance family, and shifted product-norm
summability. From these it derives the original actual source-series
summability and the exact lower-bound shift
`n = (|M|_p - s) + k`. No regular factorization, paper-root
realized-support family, `FullFlow`, equation-(5.6), permutation orbit, or
upper-error datum has been folded into this boundary. Those carriers remain
separate so that later physical bridges cannot acquire coverage implicitly.

## 8. Current actual source-orbit and strict closure checkpoint

`Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitBridge.lean`
is frozen at SHA-256
`c8b95b77580f95146a2ecd5780931daa119612dfe0a3a20f079b5c40d2ac589d`
with sixteen public declarations and projections. It does not enlarge any
molecule carrier. Its support proposition is exactly the existence of an
admissible actual-error retained placement at ambient tail count
`(|M|_p - s) + k`, independent of the source-family value. Under that support,
one representative placement, faithfulness, a transport to the complete
nonroot-permutation carrier, and a `1 / k!`-weighted full-tail/nonroot
integral equality relate the committed class-first source to the exact
paper-root actual orbit.

The target keeps the full generally nonconstant Remark-5.13 orbit with
`1 / (|M|_p - s)!`, one root factor `epsilon^(s(d-1))`, and `1 / k!`. The
off-support field is only equality of the complete finite-permutation target
aggregate with zero. It is not a statement that every permutation term
vanishes, and it derives no converse support criterion, placement coverage,
or orbit coverage. Flattened actual-orbit summability is also still a field of
the bridge. Its duplication with the later upper-class/upper-orbit control is
visible modular API debt rather than a silent carrier inference.

`Proposition512Equation539PhysicalPaperRootStrictClosure.lean` is frozen at
SHA-256
`67afddcc17cdc7f3b452ed9d109a1c3ffcbc6cb68613d4f4d18642fa0d8062b4`
with the two public theorems
`definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges` and
`definition512Equation533_of_strictPaperRootSourceBridges`. The first combines
the strict regular and actual bridges and derives unsigned upper-orbit
summability from the direct Definition-5.11 upper-class summability input,
upper naturality, density invariance, and upper integrability. The second adds
equation (5.15) and regular charted integrability to obtain the existing
conditional equation-(5.33) conclusion.

This theorem-level composition constructs neither a new molecule
representation nor its physical bridge inhabitants. The regular realized
orbit data, the actual local orbit data and aggregate off-support zero,
realized support, paper-root majorants, `FullFlow`, the retained-lift and chart
identifications, tail and nonroot integral--series inputs, equation (5.15),
density invariance, integrability, naturality, and direct upper-class
summability remain explicit. In particular, no coverage, `FullFlow`, supported
equation-(5.6) identity, positivity, or unconditional Proposition 5.12 follows
from the molecule carriers alone.

## 9. Current residual provenance and cardinality checkpoint

`Proposition512Equation539PhysicalActualErrorPaperRootSourceOrbitProvenance.lean`
is frozen at SHA-256
`c504f3262a901afd8e65a98c885297906a707e7cc579efbae32f866bd1c63807`
with 426 lines and four public declarations. It preserves the distinction
between broad retained-tail support and the source-dependent paper-root
realized range. Physical support of a Definition-5.11 error class constructs
the broad witness by using its chosen normalized representative as a strict
retained physical class and applying the exact tail-fiber equivalence. It
does not construct an equation-(5.25) source or a realized-range witness.

This carrier implication proves that an empty broad retained-tail carrier
forces the zero-extended complete target aggregate to vanish. It does not
prove vanishing of each permutation term. The same module reanchors the old
`Definition538PhysicalActualErrorSourceTailMarginalBridgeBoundary` to the
four fields of `Definition539PhysicalPaperRootActualLocalOrbitBoundary` and
uses it in a reduced ambient constructor. Thus the former standalone
off-support aggregate premise is derived, while the old marginal boundary
and flattened actual-orbit summability remain explicit. No paper-root
coverage is imported through this reanchoring.

`Proposition512Equation539PhysicalPaperRootRealizedRegularSupportBridge.lean`
is now frozen at SHA-256
`39ccd164535ffaf635022ff618051d5eb8b68846d961e4f90cb90d9694dc5de8`
with 684 lines and fifteen public declarations and projections. Its new
`Definition537PhysicalRegularTailPlacementAnchor.permutationEquivChosenNormalizedRepresentative`
helper records only that the regular anchor and chosen normalized
representative have permutation carriers of the same factorial cardinality.
That carrier-level equivalence is not a physical orbit identification. A
finite swap of two unequal target-orbit values gives the exact obstruction:
the swapped equivalence has the same cardinality data but no longer matches
the source term to its required nonroot integral. Because Remark 5.13 does
not make the orbit constant, the dependent physically aligned equivalence
field remains part of the regular boundary.

`Remark513Equation532UpperClassSummabilityCriterion.lean` is frozen at
SHA-256
`6d88438b161c6fcc1637fed430c07ba1dde6c8d0818f3365930c30a955d2e046`
with 172 lines and four public theorems. It changes no molecule carrier. It
states the exact analytic frontier: fixed-`z` upper-class summability is
equivalent to a summable Definition-5.11 class majorant, pointwise uniformity
means `forall z, exists majorant_z`, and a common envelope suffices. No such
envelope is inhabited, and the grand-canonical particle-count
`error_series_summable` condition is a different series.

## 10. Canonical marginal and particle-count grading checkpoint

`Proposition512Equation538PhysicalActualErrorSourceTailMarginalProvenance.lean`
is frozen at SHA-256
`5faff2768a1ac449882d2307e19957fb4ce1c7a02323aeb3c3a871b56c56c0c3`
with 339 lines and eight public declarations and projections. It changes no
molecule quotient. Physical support places the chosen normalized
representative in the exact retained tail fiber and thereby fixes a canonical
anchor. The separately exposed equivalence of finite permutation carriers is
only a cardinality result and is not used by the constructor. The generally
nonconstant Remark-5.13 orbit still requires `Faithful`, an aligned transport,
and the dependent source-integral-to-tail-marginal identity indexed by that
transport. These three facts form the residual boundary; none follows from
the molecule carrier alone.

`Proposition512Equation539PhysicalActualErrorPaperRootSummabilityProvenance.lean`
is frozen at SHA-256
`99d22810a621cbc3623b4ca16282e7d22cb6e0a022a38cecb2b47db14dcf5df3`
with 192 lines and two public declarations. It also changes no carrier. At
the same `z`, equation (5.34) turns direct upper-class summability into
summability of the complete unsigned permutation orbit, and the existing
paper-root assembly bounds the actual orbit termwise by that orbit. The smart
constructor therefore fills flattened actual-orbit summability internally,
without changing the ambient bridge type or using its final source-to-orbit
identity. Upper data, the canonical marginal residual through its bridge,
and every assembly inhabitant remain explicit.

`Remark513Equation532UpperParticleCountGradedEnvelope.lean` is frozen at
SHA-256
`a7fb35be6a42380e9962490d1e349d1d6fab6a63ac082ec3f0cd4ee5b63a343a`
with 180 lines and two public theorems. Its particle-count sigma is an exact
reindexing of the existing Definition-5.11 error quotient, not a replacement
or finite approximation. Nonnegativity gives the exact fiber criterion.
Bounds on all finite subsums construct genuine sums on arbitrary count
fibers, so neither countability nor finiteness is smuggled into the molecule
model. No graded envelope is inhabited, and no comparison with the distinct
signed analytic particle-tail series is asserted.

The final integrated checkpoint passes a 9,147-job build, 491 umbrella
imports, a 492-file trust audit, a 491-module/931-edge layer audit, 3,895
axiom-audited declarations, and 6,048 blueprint declarations. The remaining
frontier is physical and analytic rather than representational: aligned
marginal transport and its dependent integral equality, a summable graded
upper envelope, paper-root support and `FullFlow` inhabitants, equation
(5.6), regular termwise identification, positivity, and Proposition 5.12.

## 11. Root-fixed rigidity, aligned transport, and bounded fibers

`Proposition512Equation537Definition511TailResidualFaithfulnessRigidity.lean`
is frozen at SHA-256
`46365d5a838e7955bc5562ee33be89f0aa61e9baad678292ef8bffcbedcdbdd8`
with 142 lines and exactly two public declarations. It changes no quotient or
placement carrier. The predicate
`Definition537PhysicalErrorTailPlacementAnchor.RootFixedLineAutomorphismRigid`
quantifies over complete molecule-data automorphisms, assumes pointwise
fixing of every root particle line, and concludes identity only on the full
particle-line carrier. The theorem
`Definition537PhysicalErrorTailPlacementAnchor.faithful_iff_rootFixedLineAutomorphismRigid`
proves that this condition is exactly equivalent to residual placement
faithfulness. It neither requires atom/port/edge rigidity nor obtains a
rigidity witness from normalization.

`Proposition512Equation538PhysicalActualErrorPermutationTransportProvenance.lean`
is frozen at SHA-256
`8a37292c06137bc66c4eb19537b7f6cb0332700ffaef5213eb44f0f4007deb1b`
with 335 lines and exactly six public declarations and projections. The
transport
`definition538PhysicalActualErrorNormalizedPermutationTransport` is induced
by a Definition-5.11 molecule isomorphism and equality of the complete
normalized physical label sets. The companion
`definition538PhysicalActualErrorNormalizedPermutationTransport_relabeledPhysicalIso`
certifies physical label preservation for each transported relabeling. Thus
the generally nonconstant Remark-5.13 orbit is aligned term by term; the
construction is not the earlier arbitrary equivalence obtained from equal
factorial cardinalities. The new aligned residual structure, its two
projections, and `toCanonicalResidualBoundary` leave only `Faithful` and the
dependent full-tail-to-iterated-tail integral identity as inputs.

`Remark513Equation532UpperBoundedFiniteFibers.lean` is frozen at SHA-256
`4fe1b111279f92d7432b2fbe1396727d9de76e8f9b50d0917ad79d32e7649c80`
with 104 lines and exactly two public theorems. A quotient-level intrinsic
particle-count bound and finite fixed-count fibers for every count up to that
bound imply that the complete Definition-5.11 error quotient is finite. The
equation-(5.32) upper family is then summable by finite indexing. This route
does not alter the quotient, inspect a nonsummable fiber `tsum`, or identify
the unsigned class family with the signed Definition-4.8 particle-tail
series.

The remaining molecule-facing obstructions are explicit. Root-fixed
automorphism rigidity has no inhabitant. The aligned residual still needs the
placement-specific coordinate chart, measure/Fubini, operator, and
integrability composite proving its dependent integral identity. The
Definition-5.7 component and cluster clauses have not yet been aggregated
into the uniform particle-count bound or a finite enumeration of normalized
Definition-5.11 error classes at each bounded count.

The integrated checkpoint passes a 9,150-job build, 494 umbrella imports, a
495-file trust audit, a 494-module/935-edge layer audit, 3,905 axiom-audited
declarations, and 6,058 blueprint declarations.

## 12. Contiguous configuration Fubini and intrinsic particle bound

`Proposition512Equation538ConfigurationHeadTailFubini.lean` is frozen at
SHA-256
`dcae7cfe6bbb73dc2ed8e274f571576c7b5b53005caf9f07fac5757640fbf997`
with 182 lines and exactly eight public declarations. It changes no molecule,
placement, or quotient carrier. Instead, it splits the ordinary zero-based
configuration carrier with `q + k` coordinates into its ordered `q`-head and
`k`-tail blocks by a measurable equivalence preserving the exact product
phase volume. The coordinate lemmas identify the two blocks literally, and
the inverse is the pre-existing `configurationAppendEquiv`, so the assembled
configuration is `appendConfiguration head tail`. Full integrability gives
the head-outer, tail-inner Fubini identity required by the coordinate order in
equation (5.38).

This generic split does not choose or alter a molecule placement. A later
bridge must still prove that the placement-specific full-tail coordinates
form the corresponding `q + k` block and that its nonroot and discarded
coordinates commute with the split. That square must also transport the
relevant operator expression and integrability before it can inhabit the
dependent actual-error marginal boundary.

`Remark513Equation532UpperDefinition57ParticleCountBound.lean` is frozen at
SHA-256
`503216381294728772088bb3503dbac7e679a227047a64f88a1a922bb7ba24b8`
with 169 lines and exactly two public theorems. It preserves the literal
Definition-5.7 representative and Definition-5.11 quotient. Root incidence
and the two exact finite-fiber counts prove the intrinsic bound
`|M|_p <= s * Lambda * Lambda`, which is then lifted through the quotient.
The second theorem reduces total quotient finiteness to finiteness of the
normalized fixed-count fibers only at counts up to this bound.

The reduction is not an enumeration theorem. Normalized labels constrain the
labels of a representative but do not yet give a finite canonical code for
all possible finite atom, port, edge, and line structures. Fixed-count
quotient finiteness therefore remains uninhabited, and no finite carrier or
signed-series assumption has been added to the molecule model.

The integrated checkpoint passes a 9,152-job build, 496 umbrella imports, a
497-file trust audit, a 496-module/937-edge layer audit, 3,915 axiom-audited
declarations, and 6,068 blueprint declarations.

## Physical normalized non-root phase chart

`Proposition512Equation538PhysicalFixedRootNonrootFubini.lean` adds a
theorem-facing phase-coordinate layer without changing the molecule or
quotient model.  Under the existing normalized-label and root-label-set
hypotheses, it derives the non-root finite coordinate of a line from its
physical label, constructs the inverse line explicitly, and proves an exact
equivalence with `Fin (lineCount-s)`.  The induced configuration equivalence
preserves the literal product phase volume.

The fixed-root assembly theorem checks every finite coordinate and identifies
the physical molecule configuration with the standard root block followed by
the non-root head block.  Together with the committed head-tail split, this
gives the head-outer/tail-inner integral order of equation (5.38).  The final
theorem keeps source integrability and the pointwise operator/chart equality
as parameters; hence it does not enlarge molecule well-formedness, infer a
quotient-class identity, or add coverage or full-flow data.

The remaining molecule-facing work is now localized to the strict retained
class and operator coherence for the actual placement, root-fixed
automorphism rigidity, and finite coding of normalized fixed-count error
classes.  The integrated checkpoint passes a 9,153-job build, 497 umbrella
imports, a 498-file trust audit, a 497-module/939-edge layer audit, 3,923
axiom-audited declarations, and 6,076 blueprint declarations.

## Root-fixed action propagation in exact-error components

`Proposition512Equation537Definition511TailResidualFaithfulnessProved.lean`
proves a structural fact inside the existing molecule model.  Preservation of
serial incidence by a `MoleculeDataIso` preserves the number of predecessor
edges and hence each edge position on a well-formed oriented line.  A fixed
line fixes its edges and incident atoms.  The exact two-bottom-port valence at
an atom then propagates fixedness from one incident line to all incident
lines, and the generated molecule-component relation propagates it throughout
the complete component.

Definition 5.7 already requires every exact-error complete component to
contain a root line.  Consequently a data automorphism fixing every root line
pointwise fixes every particle line, and every physical exact-error tail
placement anchor is faithful.  This conclusion does not require identity on
atoms, ports, or edges as an extra premise; those local equalities are derived
only as proof steps.  It also does not alter the quotient, label, layer, or
link representation.

The remaining molecule-facing frontiers are the actual placement's strict
retained-class/operator coherence and finite coding of normalized fixed-count
error representatives.  The integrated checkpoint passes a 9,154-job build,
498 umbrella imports, a 499-file trust audit, a 498-module/940-edge layer
audit, 3,927 axiom-audited declarations, and 6,080 blueprint declarations.

## Normalized fixed-count coverage and bounded raw-incidence codes

`Remark513Equation532FixedCountNormalizationFinite.lean` defines the literal
carrier of normalized exact-error representatives with a fixed particle-line
count.  Canonical increasing non-root normalization covers every class in the
corresponding Definition-5.11 quotient fiber without installing a global
representative choice.  Therefore a `Finite` instance for that normalized
carrier transfers to the quotient fiber.

`Remark513Equation532BoundedRawIncidenceFiniteCode.lean` isolates the raw
incidence part of that future instance.  The five carriers are already tagged
`Fin` types.  Once atom, edge, port, line, and link counts are bounded
simultaneously, all six functional fields are encoded in a finite product and
the possible exact counts in a finite sigma.  This proves a genuine finite
family rather than incorrectly inferring finiteness from individually finite
representatives.

The proof does not yet bound the five counts for every exact representative
and does not encode `LayerData`, `InitialLinkData`, or normalized line labels.
The outstanding mathematical count step is a sufficient local upper bound
relating collision atoms in an exact cluster to its particle and recollision
counts.  Separately, the new one-field marginal constructor uses the proved
anchor faithfulness but leaves the placementwise integral/operator equality
unchanged.  The integrated checkpoint passes a 9,157-job build, 501 umbrella
imports, a 502-file trust audit, a 501-module/945-edge layer audit, 3,932
axiom-audited declarations, and 6,085 blueprint declarations.

## Source-coherent actual placement and marginal chart

`Proposition512Equation538PhysicalActualErrorSourceTailMarginalFubini.lean`
completes the placement-specific use of the physical normalized chart for the
canonical source-built actual-error sector family.  The strict retained class
of a normalized placement is transported to the orbit representative through
the already constructed physical labeled-molecule isomorphism.  The source
operator, density output, and root/head/tail configuration are then shown to
commute with the same dependent particle-count cast.

After this pointwise square, the non-root phase chart and head-tail Fubini
theorem yield the molecule non-root marginal.  The only local analytic input
is genuine integrability of the source placement term, and the existing
integrated reindexing boundary supplies it.  No molecule carrier, quotient,
layer, labeling, or link representation is changed.

The result is source-coherent rather than universal over arbitrary sector
families.  Its exact scope is enough to construct the original placement
bridge used downstream, while coverage and full-flow remain separate.  The
integrated checkpoint passes a 9,158-job build, 502 umbrella imports, a
503-file trust audit, a 502-module/948-edge layer audit, 3,936 axiom-audited
declarations, and 6,089 blueprint declarations.

## Canonical actual placement family and fixed-class orbit

`Proposition512Equation538PhysicalActualErrorCanonicalBridgeDownstream.lean`
changes no molecule carrier or quotient.  It packages the proved
source-coherent placement bridge uniformly over a Definition-5.11 class, its
physical-support witness, and the shifted tail count.  The fixed-count
consumer sums over the complete finite non-root permutation carrier of the
chosen normalized representative; no representative or orbit is collapsed.

With the existing physical Tonelli assembly, the same family reaches the
fixed-class actual physical orbit after the infinite tail-count sum.  All
strict retained classes, normalized representatives, supports, and root
configurations are inherited from the earlier exact bridges.  Cross-class
summability and paper-root support/full-flow construction remain outside this
module.  The integrated checkpoint passes a 9,159-job build, 503 umbrella
imports, a 504-file trust audit, a 503-module/950-edge layer audit, 3,940
axiom-audited declarations, and 6,093 blueprint declarations.

## Bounded single-layer normalized codes and literal cluster branches

`Remark513Equation532BoundedSingleLayerNormalizedFiniteCode.lean` is frozen
at SHA-256
`976d138d53d596c7e677816a93b32c88c419f72b6ee3977f4a312b472f96467a`,
391 lines, four public carriers, and seven public theorems.  It changes no
molecule carrier.  Instead it keeps the raw incidence object in a dependent
finite sigma and records the complete single-layer `LayerData`,
`InitialLinkData`, and normalized injective line labeling over that same raw
carrier.  The equality proof for two `LayerData` values first identifies
their bounds and only then compares the dependent fields.  Combined with the
existing normalization coverage, this closes the encoding and quotient-
transfer layers once uniform bounds on all five raw counts are supplied
explicitly.

`Remark513Equation532Definition57CAtomRecollisionReduction.lean` is frozen at
SHA-256
`7478569b516087f51fc07d0dcf9513434b52c4fcf60fc178066ced8f87f79d53`,
169 lines, two public carriers, and three public theorems.  The carriers retain
literal bottom-port identities at exact-cluster C-atoms and literal cluster
particle lines.  The target C-atom estimate is equivalent to a finite
incidence inequality, while the particle--recollision identity is equivalent
to the associated exact double count.  A literal bottom-branch equivalence
implies the bound, but the module does not construct that equivalence.

The outstanding molecule-facing proof is therefore the traversal-first
existence and uniqueness construction and exhaustivity of its classification
into the bond-below and bottom-line branches.  The five raw bounds are not
made implicit, and neither an unconditional C-atom bound nor unconditional
fixed-count quotient finiteness is claimed.

The integrated checkpoint passes a 9,161-job build, 505 umbrella imports, a
506-file trust audit, a 505-module/953-edge layer audit, 3,956 axiom-audited
declarations, and 6,109 blueprint declarations.

## Fixed-count raw-carrier bounds from collision atoms

`Remark513Equation532FixedCountRawCountReduction.lean` changes no molecule
carrier.  It derives every raw carrier count except collision atoms from the
existing exact molecule structure at fixed particle count: the forest
controls O-atoms, C/O atoms partition the atom carrier, every atom has four
ports, every edge injects into a port or a port-free line end, and every
initial link injects into an unordered pair of bottom ends.  Combined with
the normalized finite code, a single uniform collision-atom bound now
implies fixed-count Definition-5.11 quotient finiteness.

The collision-atom bound remains explicit and uninhabited.  This module does
not alter cluster ownership, line orientation, link identity, or the
recollision normalization, and it does not consume the separate
bottom-branch equivalence criterion.

The integrated checkpoint passes a 9,162-job build, 506 umbrella imports, a
507-file trust audit, a 506-module/954-edge layer audit, 3,958 axiom-audited
declarations, and 6,111 blueprint declarations.

## Literal branch classification and global C-atom partition

`Remark513Equation532Definition57BottomBranchEquiv.lean` is frozen at 1,173
lines and SHA-256
`87e628a2eadc92dc220b9b62927e51281952e0860af6b2c405404a0dfc5a37d5`.
Its exact public surface is
`Boltzmann.HardSphere.definition57ExactClusterBottomBranchEquiv` and
`Boltzmann.HardSphere.definition57ExactClusterCAtom_card_le_particle_add_recollision_toNat`.
The equivalence classifies a C atom's literal bottom port by the containing
maximal O-segment: a later traversal segment gives its physical
post-deletion bond, while the traversal-first segment gives its physical
particle line.  The inverse uses those same objects.  No carrier, orientation,
port identity, bond identity, or line identity is replaced by a cardinal
surrogate.  Consequently every exact cluster satisfies the unconditional
bound `#C <= particleNumber + recollisionNumber.toNat`.

`Remark513Equation532Definition57GlobalCollisionBound.lean` is frozen at 177
lines and SHA-256
`7189735fddb4bed59bb9877478c7f3dabea6501bbe4c2abd3ff112fea696f57c`.
Its sole public theorem is
`Boltzmann.HardSphere.definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma`.
The theorem partitions the existing collision-atom carrier by an actual
exact-cluster owner determined from each atom's bottom port.  A private,
explicit owner-fiber equivalence connects that implementation partition to
the paper-facing cluster C-atom subtype.  Together with the exact cluster
partition and the `Lambda` and `Gamma` bounds, this proves
`collisionAtoms.card <= p * (Lambda + Gamma)` without changing the normalized
molecule representation.

`Remark513Equation532Definition511FiniteSummability.lean` is frozen at 77
lines and SHA-256
`0bcbc43fd5a0a27b73e0fbc8c943e766364423def1546ac38db0b91aa788a53b`.
Its exact public surface consists of
`Boltzmann.HardSphere.definition511FError_fixedParticleCount_finite`,
`Boltzmann.HardSphere.definition511FError_finite`, and
`Boltzmann.HardSphere.definition511FErrorEquation532UpperSummable`.
These theorems make the fixed-count fibers and the whole Definition-5.11
quotient finite and give fixed-root upper summability.  The last endpoint
still takes realizations, naturality, density, density invariance, an
integrable family, and `z`; it does not construct equation (5.6), `FullFlow`,
or Proposition 5.12.

The integrated checkpoint passes a 9,165-job build, 509 umbrella imports, a
510-file trust audit, a 509-module/959-edge layer audit, 3,964 axiom-audited
declarations, and 6,117 blueprint declarations.

## Finite dependent Remark-5.13 orbit adapters

Finiteness of `Definition511FError` propagates through the exact dependent
Remark-5.13 orbit carrier because every normalized representative's
`NonrootLinePermutation` fiber is finite.  Thus any real-valued function on
that carrier is summable by `Summable.of_finite`.  Three frozen adapters use
this carrier fact without changing the quotient, normalized representative,
permutation fiber, or physical orbit term:

- `Proposition512Equation539PhysicalPaperRootStrictFiniteSummabilityClosure.lean`
  is frozen at 180 lines and SHA-256
  `cd25a904de931f82576001cc87de18bcabc6d2172a57bbf46c7dc7daba7830bb`.
  Its exact two-name public surface is
  `Boltzmann.HardSphere.definition539PhysicalPaperRootGlobalIdentityClosure_of_strictBridges_finiteUpperClass`
  and
  `Boltzmann.HardSphere.definition512Equation533_of_strictPaperRootSourceBridges_finiteUpperClass`.
  The global identity closure retains only the regular source bridge, actual
  source bridge, and upper integrable family.  The conditional equation-
  (5.33) endpoint still needs density covariance, upper naturality, regular
  integrability, and upper integrability to state and identify its
  paper-facing terms.
- `Proposition512Equation539PhysicalActualErrorPaperRootFiniteSummabilityProvenance.lean`
  is frozen at 79 lines and SHA-256
  `c0a6dc7a187e24d0c1994b6ccd101e0d411b65faf13d8d84fc66801bb8e8df82`.
  Its sole public constructor is
  `Boltzmann.HardSphere.definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit`.
  It preserves the existing `classFirst` boundary and the source-tail-
  marginal bridge for every error class, physical support, and tail count.
  It does not construct the supplied post-`L1` assembly, `FullFlow`, or a
  placement-coverage result.
- `Proposition512PhysicalConcreteRecurrenceFiniteSummability.lean` is frozen
  at 96 lines and SHA-256
  `8b0df56ad05f616358f56acd6e84ccc7f6924e77cce8a2572c4b72d6c1d6d2a3`.
  Its sole public constructor is
  `Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_finiteErrorClasses`.
  It removes only the old all-roots summability argument and preserves all
  other recurrence-boundary data.

These are summability adapters rather than new molecule representations or
new analytic estimates.  In particular, Proposition 5.12 remains
conditional.  The three modules pass strict trust-zero, warnings-as-errors,
target-build, permitted-axiom, private-surface, import-layer, and hygiene
checks.  The integrated checkpoint passes a 9,168-job build, 512 umbrella
imports, a 513-file trust audit, a 512-module/967-edge layer audit, 3,968
axiom-audited declarations, and 6,121 blueprint declarations.

## Generic actual source-orbit finite provenance

`Proposition512Equation539PhysicalGlobalActualErrorFiniteSummabilityProvenance.lean`
is frozen at 82 lines and SHA-256
`1f6d90de131bb03cd3fd8ee65ee7c4a5c8cc9776d3a9e5ec4dc81b87539c7d31`.
Its sole public constructor is
`Boltzmann.HardSphere.definition539PhysicalGlobalActualErrorSourceOrbitBridgeBoundary_of_sourceTailMarginalBridges_finiteOrbit`.

The constructor preserves the literal dependent Remark-5.13 carrier.  Its
explicit inputs are the common integrated normalized-tail reindexing
boundary and a source-tail-marginal bridge for every exact error class,
physical support witness, and tail count `k`.  Each fixed-class source-orbit
bridge receives the same reindexing boundary and its corresponding marginal
family.  Since the exact Definition-5.11 quotient and every normalized
nonroot-permutation fiber are finite, `Summable.of_finite` supplies the
flattened actual-orbit field without changing any molecule, representative,
support, or permutation identity.

The adapter does not construct the supplied post-`L1` assembly, `FullFlow`,
placement coverage, or the separate regular orbit.  It supplies no
unconditional Proposition-5.12 endpoint.  Strict and independent audits
pass.  The integrated checkpoint passes a 9,169-job build, 513 umbrella
imports, a 514-file trust audit, a 513-module/969-edge layer audit, 3,969
axiom-audited declarations, and 6,122 blueprint declarations.

## Regular Definition-5.11 finiteness and regular-orbit adapters

`Remark513Equation532Definition511RegularFinite.lean` is frozen at 264
lines and SHA-256
`901c3fb9aa54730a5addf50fef5278f0e936ce9c39573687a0430694f8bd90ee`.
Its sole public theorem,
`Boltzmann.HardSphere.definition511F_finite`, proves finiteness of the literal
regular Definition-5.11 quotient.  Its nine helper declarations are private.
The proof preserves the exact regular representative subtype and quotient:
normalization changes only labels, the generic finite code retains the full
single-layer molecule data, and the collision and particle bounds use the
paper-facing exact cluster carriers.  The regular `< Lambda` component bound
is used directly; no error saturation clause or additional positivity
hypothesis is imported.

`Proposition512Equation539PhysicalRegularFiniteSummabilityProvenance.lean`
is frozen at 164 lines and SHA-256
`1fcdbf16cf93c2965c7e1e1104a5b78df64a219d8576d190bd73322d75115265`.
Its two public constructors are
`Boltzmann.HardSphere.Definition539PhysicalGlobalRegularSourceOrbitBridgeBoundary.of_finiteClasses`
and
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_finiteClasses`.
They do not change the dependent Remark-5.13 orbit carrier or its chosen
normalized representatives.  The generic constructor retains the source
reindexing and all fixed-class bridges.  The support-aware constructor retains
the class-first source, normalized-permutation equivalence, supported physical
identity, off-support zero statement, Penrose compatibility, and the
integral--series interchange boundary.

Only the finite outer class--permutation orbit is discharged.  The infinite
tail-count `k` series and all physical and integral premises remain.  No third
assembly constructor is needed because the concrete assembly already carries
the generic bridge.  These modules add no unconditional Proposition-5.12
claim.  The integrated checkpoint passes a 9,171-job build, 515 umbrella
imports, a 516-file trust audit, a 515-module/974-edge layer audit, 3,972
axiom-audited declarations, and 6,125 blueprint declarations.

## Pointwise and high-level finite-orbit adapters

`Proposition512Equation533PhysicalConcreteSourceFiniteSummability.lean` is
frozen at 75 lines and SHA-256
`9fea4fe838663ee1d43edee436d22bbf3aabd74927eecb17088dd09c5049d4b7`.
Its only public declaration is
`Boltzmann.HardSphere.Definition512Equation533PhysicalConcreteSourceBoundary.of_finiteErrorClasses`.
It preserves the literal pointwise equation-(5.33) boundary and fills only
the finite error class--permutation orbit summability field.

`Proposition512Equation539PhysicalConcreteSourceOrbitFiniteSummabilityProvenance.lean`
is frozen at 86 lines and SHA-256
`2359b10f989c807deae60f1f2e24efef8d335e8f6b7b8f636cc55b28428e72ca`.
Its only public declaration is
`Boltzmann.HardSphere.Definition539PhysicalConcreteSourceOrbitAssemblyBoundary.of_finiteClasses`.
It combines the already finite regular and actual flattened orbits while
retaining the same normalized-tail reindexing, regular class bridges, and
actual source-tail-marginal bridges.

`Proposition512PhysicalConcreteRecurrenceHighLevelFiniteSummability.lean` is
frozen at 203 lines and SHA-256
`018a027cc28b0f95d64c640b5efb9be30a577814bfc692a86cb926eea5da4c35`.
Its exact public declarations are
`Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_equation529Factorized_permutationEquivariant_finiteErrorClasses`,
`Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_equation529ExactSectors_finiteErrorClasses`,
and
`Boltzmann.HardSphere.Definition512PhysicalConcreteRecurrenceBoundary.of_canonicalBoundedExactSectors_finiteErrorClasses`.
No intermediate carrier, first-layer, dynamics-only, or bounded-factorized
wrapper is added.

None of these adapters changes a molecule carrier, quotient, representative,
support witness, permutation, or Penrose family.  Finiteness discharges only
the outer dependent orbit.  Infinite tail-count `k` arguments,
`sourceAssembly`, equation-(5.15) covariance, density covariance, regular
and upper integrability, upper naturality, `actualAssembly`, `FullFlow`, and
coverage remain external boundaries.  No unconditional Proposition-5.12
claim is introduced.

The integrated checkpoint passes a 9,174-job build, 518 umbrella imports, a
519-file trust audit, a 518-module/983-edge layer audit, 3,977 axiom-audited
declarations, and 6,130 blueprint declarations.

## Source-coherent paper-root actual and uniform source-assembly adapters

`Proposition512Equation539PhysicalActualErrorPaperRootSourceCoherentFiniteSummabilityProvenance.lean`
is frozen at 161 lines and SHA-256
`15921f3af91c534b1308b481cd5906cba2d555c0d50015ba36301781e0f31865`.
Its one public declaration is
`Boltzmann.HardSphere.definition539PhysicalPaperRootActualAmbientBridgeBoundary_of_classFirst_finiteOrbit`,
and its two helpers are private.  The only explicit input is the existing
paper-root actual `classFirst` boundary.  The complete paper-root post-`L1`
assembly remains an implicit parameter, so its `realizedSupport`,
`paperRootMajorants`, `fullFlow`, Tonelli bridge, realization chart, tail
integrability, and nonroot integral--`tsum` data remain present.  The adapter
constructs the source-tail marginal bridges without changing any exact error
class, physical support witness, normalized anchor, or nonroot permutation.

`Proposition512Equation539PhysicalConcreteSourceOrbitAssemblyFamily.lean` is
frozen at 82 lines and SHA-256
`a8fe27432c8d2c551afa5acf606ec0e8eb0b3d1a3a00d9a34ab751f50b17cdcc`.
Its one public declaration is
`Boltzmann.HardSphere.definition539PhysicalConcreteSourceOrbitAssemblyFamily_of_sourceCoherentReindexing_finiteClasses`.
It retains `reindexing : ∀ z, ...` and
`regularClassBridge : ∀ z definition511Class, ...`.  Only the actual marginal
family and the two finite outer class--permutation summability fields are
generated.

No molecule carrier, quotient, chosen representative, support witness, or
permutation orbit is replaced.  Neither module constructs `actualAssembly`,
the paper-root assembly, their `FullFlow` data, the rootwise reindexing, the
regular bridge family, or any coverage statement.  Infinite `k`-series and
the remaining physical and analytic assumptions persist, and Proposition
5.12 is not made unconditional.

The integrated checkpoint passes a 9,176-job build, 520 umbrella imports, a
521-file trust audit, a 520-module/987-edge layer audit, 3,979 axiom-audited
declarations, and 6,132 blueprint declarations.

## Actual-error transport into the broad normalized-tail boundary

`Proposition512Equation538PhysicalIntegratedNormalizedTailReindexingActualProvenance.lean`
is frozen at 227 lines and SHA-256
`e33bfff6d43baf99a2ec2f4b8b5fbf929bb83f6b0ac19f2988525d9ab12b95d1`.
Its only public declaration is
`Boltzmann.HardSphere.Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRootActual`,
and its two supporting declarations are private.

No carrier is replaced.  The actual retained fixed-tail index in
`actualClassFirst` is already the index used by the broad boundary, so its
countability, term integrability, and integrated-norm summability are reused
directly.  Physical support is representative-independent; consequently an
unsupported error class has no residual placement, which extends the
support-conditional covariance field to the complete actual class carrier.
The exact lower-bound shift then transports the shifted actual product norm
to the ambient product carrier.

The regular molecule carrier remains broad.  The constructor still asks for
its fixed-tail countability, term integrability, integrated-norm summability,
aggregate covariance, and ambient product-norm summability.  A realized
regular placement subtype cannot inhabit those broad obligations without a
coverage theorem or a termwise zero-extension bridge.  Thus no infinite-`k`,
physical, or analytic premise is erased, and Proposition 5.12 is still
conditional.

The integrated checkpoint passes a 9,177-job build, 521 umbrella imports, a
522-file trust audit, a 521-module/988-edge layer audit, 3,980 axiom-audited
declarations, and 6,133 blueprint declarations.

## Broad regular finite carriers and realized zero-extension provenance

`Proposition512Equation537PhysicalRegularPairTailFinite.lean` is frozen at
580 lines and SHA-256
`a47ed79aa8c846ea37e69c007d15f169fd4af06ebcd3dad4ba0b0b7f02ffa7a8`.
Its two public theorems are
`Boltzmann.HardSphere.definition537PhysicalRegularPairTailFiberIndex_finite`
and
`Boltzmann.HardSphere.definition510Equation526PhysicalRegularPairClass_finite`;
all thirty-two codec, count-bound, anchor, and fiber lemmas are private.  No
molecule carrier or quotient is replaced.  The discarded complement is
covered by a bounded finite code preserving its literal ambient labels,
single layer, C-molecule condition, cluster bounds, and absence of initial
links.  The complete broad tail index is finite, and the strict pair-class
statement follows through the existing exact equivalence.

`Proposition512Equation538PhysicalPaperRootRealizedRegularBroadProvenance.lean`
is frozen at 579 lines and SHA-256
`84683f34a1edd7b45cfd8327e41412dc614e2d1024756e34232cf849a96c20e1`.
It has three public declarations and four private helpers.  The theorem
`Boltzmann.HardSphere.definition537PhysicalRegularIntegratedSubsetSourceTerm_eq_paperRootRealizedFactorized`
keeps the broad carrier and proves that its exact subset term is the
realized factorized placement series after canonical zero extension.
Unsupported broad placements vanish term by term; they are not identified
with supported placements and no coverage theorem is assumed.  The same
bridge lets a paper-root regular `classFirst` boundary furnish broad
`regularCovariance` and ambient `regular_product_norm_summable` fields.

The molecule-level finite result removes the earlier countability obstacle,
but it does not manufacture analytic data.  R2 termwise `Integrable` and R3
fixed-tail integral-norm summability remain the next chain.  Once a finite
term family exists its summability is combinatorial, but no completed
constructor is recorded before production verification.  Infinite-`k`
summability, physical realization inputs, and Proposition 5.12 remain
conditional.  No final integrated metrics are recorded here.

## Complete broad reindexing from the two paper-root class-first boundaries

`Proposition512Equation538PhysicalPaperRootBroadReindexingProvenance.lean`
is frozen at 187 lines and SHA-256
`c2a9daa1af46b160219ad1d80a0b5f4fa05a9620f060b855a283e3ac06f3a060`.
Its two public declarations are
`Boltzmann.HardSphere.Definition538PhysicalPaperRootRealizedRegularClassFirstBoundary.regular_term_integrable`
and
`Boltzmann.HardSphere.Definition538PhysicalIntegratedNormalizedTailReindexingBoundary.of_paperRoot`;
its two finite-carrier helpers are private.

The molecule carriers are unchanged.  An in-range broad regular pair is
repackaged as its exact realized pair--subset--placement--complement index,
so the realized fixed-tail integrability certificate applies literally.  An
off-range pair retains its broad type but its operator is zero by the
canonical paper-root zero extension.  Unconditional finiteness of that same
broad carrier supplies countability and integral-norm summability.  The
prior broad-provenance bridge supplies regular covariance and product-norm
summability, and the existing `of_paperRootActual` adapter supplies the
actual fields.  Consequently `regularClassFirst` and `actualClassFirst`
construct the complete broad reindexing boundary with no extra premise, and
the preceding historical R2/R3 obstruction is closed.

This result assumes no placement coverage and performs no cardinal-only
carrier replacement.  Infinite-`k` summability remains inside the supplied
class-first data.  The physical construction of `classFirst`, factorization,
integration, `localOrbit`, and `actualClassFirst` remains outside this
adapter, as do the downstream regular fixed-class bridge, source assembly,
`FullFlow`, and Proposition 5.12.  The integrated checkpoint passes a
9,180-job build, 524 umbrella imports, a 525-file trust audit, a
524-module/996-edge layer audit, 3,987 axiom-audited declarations, and 6,140
blueprint declarations.

## Direct paper-root orbit assembly without a broad fixed-class carrier bridge

`Proposition512Equation539PhysicalPaperRootBroadOrbitAssembly.lean` is frozen
at 242 lines and SHA-256
`4b2a8d353f6fea3168dfee5fa96dcca468d083739b998cab8fb91c02f290a851`.
Its sole public API is
`Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootClassFirst`;
one helper is private.

No molecule carrier is replaced in this adapter.  The broad class-first
regular series is converted, through the exact normalized-tail reindexing
identities, back to the same integrated broad regular source.  The
support-aware paper-root bridge then identifies that source with every member
of the complete dependent Remark-5.13 permutation orbit.  This allows the
generic broad regular `classBridge` structure to be bypassed, but it does not
assert that broad placements are covered by realized placements, identify
carriers merely by equal cardinality, or make the permutation orbit constant.

The conclusion is the existing `Definition512Equation539PhysicalOrbitAssemblyBoundary`
on the literal regular post-`L1` orbit and the unchanged source-derived
actual-error orbit.  The actual source-tail marginal family and its finite
flattened-orbit summability are constructed internally from the broad
boundary and the supplied physical Tonelli assembly.  Regular orbit
summability remains a field of the supplied support-aware regular bridge.
The regular bridge, actual class-first boundary, and actual assembly still
carry the relevant physical, support, coordinate, Fubini, and analytic data;
the adapter does not construct factorization, `FullFlow`, covariance, or
integral--series interchange.  It adds no equation-(5.33) wrapper and does not
close Proposition 5.12.  The integrated checkpoint passes a 9,181-job build,
525 umbrella imports, a 526-file trust audit, a 525-module/1,001-edge layer
audit, 3,988 axiom-audited declarations, and 6,141 blueprint declarations.

## Fixed-tail actual finiteness and exact broad zero extension

`Proposition512Equation538PhysicalPaperRootActualErrorFiniteClassFirst.lean`
is frozen at 109 lines and SHA-256
`e0ab3e58bcfced786feee2addf1ac6ca7619f9bffcba17864ea2d8a7a693cd9d`.
It has two public declarations and one private placement-fiber helper.  The
theorem
`Boltzmann.HardSphere.definition537PhysicalActualErrorRetainedTailIndex_finite`
proves finiteness of the literal dependent retained carrier at fixed `n`:
the Definition-5.11 error quotient, its admissible subset, and the honest
physical placement fiber are all retained.  The constructor
`Boltzmann.HardSphere.Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_termIntegrable`
uses this same carrier to derive fixed-tail countability and integral-norm
summability.  It does not replace the carrier by an equicardinal code and it
does not derive termwise `Integrable`, support-conditional covariance, or the
infinite class-by-tail shifted product-norm summability.

`Proposition512Equation538PhysicalActualErrorPaperRootBroadTonelliAdapter.lean`
is frozen at 497 lines and SHA-256
`5b86cceb654f13b1917e8391ad9a013f102657609640d6317d3200bc6cb2224a`.
It exposes
`Boltzmann.HardSphere.Definition538Equation517PhysicalActualErrorPostL1TonelliAssemblyBoundary.of_paperRoot`
and
`Boltzmann.HardSphere.definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies`.
The broad molecule and quotient carriers remain literal.  A realized
paper-root complement is included injectively in the broad strict
error-complement fiber.  On that exact image the supplied paper-root
discarded block is used; outside the image both the broad discarded block and
the physical pair operator are zero.  This termwise zero extension, together
with the supplied paper-root equation-(5.6) full-flow identity, yields the
generic majorant and Tonelli assembly without a placement-coverage theorem.

The complete broad fiber is not identified with the realized fiber.  An
explicit duplicate-free `broadEnumeration` of every broad strict complement
fiber and the paper-root Tonelli assembly remain premises.  No surjectivity,
cardinality-only carrier transport, orbit constancy, or new `FullFlow`
premise is asserted.  The endpoint retains the source-derived actual-error
orbit and combines the constructed generic assembly with the supplied actual
class-first and support-aware regular boundaries.

`Proposition512Equation533PhysicalOrbitAssemblyConsumer.lean` is frozen at
120 lines and SHA-256
`7fbd184a634ff62278474c1b516511f3fc3942cbb2b3b8708f19cea8d814a1d9`.
Its sole public theorem,
`Boltzmann.HardSphere.Definition512Equation533PhysicalConcreteSourceBoundary.equation533_of_physicalOrbitAssembly`,
consumes exactly that existing physical-orbit assembly to prove the unchanged
equation-(5.33) statement.  It changes no molecule carrier and adds no second
equation-(5.33) wrapper.  Regular support alignment and summability,
termwise actual integrability, infinite-`k` control, the remaining physical
and analytic inputs, and Proposition 5.12 remain conditional.  The integrated
checkpoint passes a 9,184-job build, 528 umbrella imports, a 529-file trust
audit, a 528-module/1,006-edge layer audit, 3,993 axiom-audited declarations,
and 6,146 blueprint declarations.

## Exact broad actual-error complement finiteness

`Proposition512Equation537PhysicalRegularPairTailFinite.lean` is refrozen at
733 lines and SHA-256
`575e1c5f527a6c502584ac0737ded8ad65bc6e8356acd083449dab93bc7b4a60`.
Its public surface now contains three finite theorems and its implementation
contains thirty-eight private helpers.  The new theorem
`Boltzmann.HardSphere.definition510Equation517PhysicalErrorDiscardedComplementFiber_finite`
applies to the literal strict quotient fiber over any physical actual-error
retained class.  The retained representative is chosen only inside the
proof.  Its discarded molecule preserves the exact ambient label complement,
single-layer condition, C-molecule condition, cluster bounds, and zero-link
condition.  A bounded raw incidence and labeling code proves the anchored
carrier finite, and an exact physical quotient surjection returns to the
original fiber.

No public codec or representative carrier is introduced.  The thirty-eight
mechanical declarations remain private, and the two pre-existing regular
finite APIs are unchanged.  In particular, the error fiber is not replaced
by the regular fiber, a realized paper-root fiber, or an unrelated carrier of
the same cardinality.

The downstream
`Proposition512Equation538PhysicalActualErrorPaperRootBroadTonelliAdapter.lean`
is refrozen at 521 lines and SHA-256
`da9dd8425474e242c8d8a89e7d319155d501efdcede41276b147ce389f57b000`.
It has two public declarations and nine private helpers.  This supersedes its
earlier 497-line SHA-256
`5b86cceb654f13b1917e8391ad9a013f102657609640d6317d3200bc6cb2224a`:
the same `of_paperRoot` and
`definition512Equation539PhysicalOrbitAssemblyBoundary_of_paperRootAssemblies`
APIs no longer accept a `broadEnumeration` premise.  A private constructor
uses the new finite theorem to package an exact
`Fin card ≃` literal-broad-fiber equivalence, which is then consumed by the
unchanged finite-sum bridge.

This construction asserts neither realized-to-broad coverage nor a
cardinality-only carrier substitution.  The paper-root actual assembly,
actual class-first boundary, support-aware regular bridge, termwise
integrability, infinite-`k` control, remaining physical and analytic inputs,
and Proposition 5.12 remain conditional.  The refrozen checkpoint passes a
9,184-job build, 528 umbrella imports, a 529-file trust audit, a
528-module/1,007-edge layer audit, 3,994 axiom-audited declarations, and
6,147 blueprint declarations.

## Canonical label transport and the fixed-head integrability boundary

The exact fixed-head actual-error result is now isolated in
`Proposition512Equation538PhysicalPaperRootActualErrorTailSliceIntegrability.lean`,
frozen at 184 lines and SHA-256
`53aeca550f2f28a1a8cc2421b5bde2916f86260b3934f59fea82c51827257855`.
Its one public theorem,
`Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalPlacement_tailSlice_integrable_of_paperRoot`,
has two private helpers.  It preserves the literal physical source term and
proves integrability only in the discarded-tail coordinate after fixing the
normalized physical head.  The theorem uses the exact source-coherent
sector equality; it neither changes the carrier nor identifies distinct
placements by cardinality.

This molecular statement does not supply joint integrability in the
nonroot and discarded coordinates.  Slice integrability together with an
integrable signed marginal is insufficient because the signed marginal may
hide cancellation.  The locked paper's pages 48--49 use a summation exchange
and Proposition 4.5(4) `L1` invariance, not a converse from a signed marginal
to joint norm control.  A future joint theorem must retain the literal
product carrier and prove integrability of a nonnegative norm majorant.
Transport to arbitrary subsets and placements separately requires exact
covariance of the operator, previous signed density, and configuration
coordinates under the root-fixed normalization permutation.

The regular permutation carrier now has a non-cardinal physical transport in
`Proposition512Equation539PhysicalRegularCanonicalNormalizationTransportProvenance.lean`,
frozen at 279 lines and SHA-256
`0460da3fe35c4b32b3f5e2b5778647237f9283a864548c1f7111799cc934c174`.
It exposes
`Boltzmann.HardSphere.regularCanonicalNormalizationPermutationTransport`
and
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary.of_canonicalNormalization_finiteClasses`,
with eight private helpers.

The anchor is converted to its exact regular representative and then
canonically normalized.  This normalization changes labels but leaves the
molecule data definitionally unchanged, so the source nonroot-permutation
carrier is unchanged.  Same Definition-5.11 class provenance yields a
Definition-3.3 isomorphism from the normalized anchor to the chosen
normalized representative.  Their complete normalized label sets agree in
the orientation required by `Remark513OrbitTransport`, which gives an exact
physical-label-matching equivalence and a private relabeled physical
isomorphism witness.  No equivalence is selected from a factorial or other
cardinality identity.

The additive constructor consumes that exact equivalence and regular-class
finiteness.  It automates only permutation indexing and flattened target
summability.  It retains the class-first source and the same four physical
or analytic premises: supported placement equality, off-support target zero,
Penrose `tsum` compatibility, and integral--`tsum` interchange.  These
premises, joint actual-error `L1`, termwise normalization covariance, and
Proposition 5.12 remain outside the proved molecular core.
The integrated checkpoint passes a 9,186-job build, 530 umbrella imports, a
531-file trust audit, a 530-module/1,011-edge layer audit, 3,997
axiom-audited declarations, and 6,150 blueprint declarations.

## Exact canonical full-tail product boundary

`Proposition512Equation538PhysicalPaperRootActualErrorCanonicalJointL1.lean`
is frozen at 276 lines and SHA-256
`af9619fedcd05fc2474d747e93f5077e3f22bc8bb6d2b05c333aa044e341396b`.
It has one public theorem,
`Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalPlacement_fullTail_integrable_of_jointMeasurable_normMarginal`,
and three private helpers.

The source carrier is not replaced by a molecule-index cardinality model.
It is split exactly into the first `|M|_p - s` phase coordinates and the
final `k` coordinates, with `appendConfiguration` as the inverse and literal
product volume as the transported measure.  The committed canonical
fixed-head theorem supplies every discarded-coordinate slice.  Joint
`AEStronglyMeasurable` and integrability of
`head ↦ ∫ tail, ‖sourceTerm (append head tail)‖` remain explicit and
are exactly the data used by the product integrability theorem.

The norm marginal is nonnegative and cannot be reconstructed from the
already integrated signed marginal, whose cancellations lose absolute-value
control.  Likewise, slice measurability is not a replacement for joint
product measurability.  The conclusion retains the canonical normalized
admissible subset and its honest normalized placement.  No molecule
isomorphism or cardinal argument transports it to a different subset or
placement.  Such a step still requires termwise normalization covariance of
the operator, previous signed density, and configuration coordinates.
Infinite-`k` summability, remaining physical and analytic inputs, and
Proposition 5.12 remain conditional.
The integrated checkpoint passes a 9,187-job build, 531 umbrella imports, a
532-file trust audit, a 531-module/1,012-edge layer audit, 3,998
axiom-audited declarations, and 6,151 blueprint declarations.

## Full-tail physical normalization boundary

`Proposition512Equation538PhysicalActualErrorFullTailNormalizationTransport.lean`
is frozen at 290 lines and SHA-256
`cb9e227634b1decd1e2e0df147a977610405b51efb887d09375544238e552f72`,
with one direct import, two public declarations, and no private declarations.
It introduces
`Boltzmann.HardSphere.Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary`
and
`Boltzmann.HardSphere.Definition538PhysicalActualErrorFullTailNormalizationResidualBoundary.arbitraryPlacement_fullTail_integrable_of_canonicalJointL1`.

The molecular part of the residual is exact.  Its ambient permutation acts
on the literal carrier `Fin (|M|_p - s + k)` and maps the actual physical
tail subset to the normalized first block.  A Definition-3.3
`LabeledMoleculeIso` aligns the arbitrary representative with the canonical
anchor representative after its selected nonroot relabeling.  Its built-in
root-label equation preserves every root label, and a separate pointwise
field identifies every nonroot label with the image under the same ambient
tail permutation.  Thus no cardinality-only carrier equivalence is accepted
as physical normalization provenance.

Literal almost-everywhere covariance is still a supplied analytic field.
Once it is given, the canonical joint-`L1` theorem and exact
measure-preserving configuration relabeling yield integrability of the
unrelabelled arbitrary-placement term.  The exact subset map, molecule
isomorphism, and tail-label map are deliberately retained even though the
final analytic proof consumes only the two permutations and covariance:
they rule out a physically unaligned witness.

This module does not construct the residual or derive operator and
previous-density covariance.  Canonical joint measurability and the
nonnegative norm marginal remain explicit, and no all-placement constructor
or infinite-`k` statement follows.  The remaining physical and analytic
interfaces and Proposition 5.12 remain conditional.
The integrated checkpoint passes a 9,188-job build, 532 umbrella imports, a
533-file trust audit, a 532-module/1,013-edge layer audit, 4,000
axiom-audited declarations, and 6,153 blueprint declarations.

## All-placement class-first and supported regular reduction scope

`Proposition512Equation538PhysicalActualErrorAllPlacementClassFirst.lean`
is frozen at 183 lines and SHA-256
`af63474c9a7eeef9dc2f404ddc702b551fe0a6a935d045426eac9099ae4f361d`,
with two direct imports, one public declaration, and no private declarations.
The declaration is
`Boltzmann.HardSphere.Definition538PhysicalPaperRootActualErrorClassFirstBoundary.of_paperRoot_canonicalJointL1_fullTailNormalization`.

The proved molecular and finite-carrier content is exact.  If
`q = |M|ₚ - s`, an arbitrary honest subset at ambient count `n` supplies
`q ≤ n`, after which dependent substitution by `n = q + k` transports the
subset, placement, configuration type, and source expression together.
Support comes from the honest placement itself.
`residual.canonicalPermutation` aligns the canonical joint data, and the existing
finite fixed-`n` route derives the class-first finite-carrier obligations.
`canonicalJointMeasurable`, `canonicalNormMarginalIntegrable`, the full
`normalizationResidual` family, subset `covariance`, and infinite shifted
`shiftedProductNormSummable` remain explicit.  No residual, covariance, or
infinite-`k` estimate is constructed here.

`Proposition512Equation539PhysicalPaperRootRegularSupportedPlacementReduction.lean`
is frozen at 495 lines and SHA-256
`8031517e8c9407112f8703da5554ff0ccd71dc03cb8a4b5c0422a41c59828953`,
with two direct imports, two public declarations, and eight private helpers.
It introduces
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary`
and
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularSupportedPlacementReductionBoundary.to_supportedPlacementFullTail_eq_nonrootPhysical`.

This boundary isolates the genuinely unproved molecular/operator content
for one supported regular placement into two fields: `source_pointwise`,
coherence of the factorized source with the canonical-charted Penrose
expression, and `target_tailIntegral_interchange`, commutation of the
fixed-`k` Penrose expression with tail integration.
Existing class-first `Integrable`, exact head-tail splitting and Fubini, the
normalized nonroot chart, and product-volume preservation discharge the
rest.  The module does not produce a retained-lift identification or a
continuity theorem.  It uses no cardinality replacement, orbit constancy,
or aggregate cancellation.

The missing actual covariance and infinite-`k` estimate, these two regular
residuals, the higher support and infinite-sum interfaces, all remaining
physical and analytic boundaries, and Proposition 5.12 remain outside the
proved molecular core.
The integrated checkpoint passes a 9,190-job build, 534 umbrella imports, a
535-file trust audit, a 534-module/1,017-edge layer audit, 4,003
axiom-audited declarations, and 6,156 blueprint declarations.

## Concrete equation-(5.29) integration and normalization-conjugacy scope

`Proposition512Equation539PhysicalRegularPenroseIntegralInterchange.lean`
is frozen at 150 lines and SHA-256
`93c27653a629c41bcd6d777c91981f4b62741724c5839b671ce4d4114cbf7b90`,
with three direct imports, one public declaration, and one private helper.
Its API is
`Boltzmann.HardSphere.Definition510Equation529CarrierExactFactorizedRealization.integral_chartedArtificialPenroseOperator_eq_of_supportInjective`.

The molecular carrier is exact: a selected
`Definition510Equation529CarrierExactFactorizedRealization`, one
`Definition57OneLayerMolecule`, and one normalized line chart.  The truncated
factor multiplier must be the same molecule indicator used by the associated
transport, and that transport must be injective on the indicator-one support.
Under precisely these two provenance facts, the charted artificial Penrose
operator commutes with any parameter integral.  The scope does not include
arbitrary linear endomorphisms, an arbitrary bare Penrose family, hidden
`L1`/Fubini reasoning, cardinality-selected transports, or constant
permutation orbits.

The paper's transport statement is integral in scope.  Locked PDF page 35,
Proposition 4.5(4), states preservation of the `L1` integral.  Pages 48--49
first reorganize the source into equation (5.38), whose discarded-tail
variables remain inside a parenthesized integral, and only then use that
invariance.  Hence the supported regular `source_pointwise` residual lies
outside the proved molecular content.  The faithful molecular frontier is
an integrated composition of the full complementary flow, a concrete lift
of the retained equation-(5.29) operator, exact normalized-chart covariance,
the fixed-retained `L1` identity, and the new commute theorem.

The ignored 1,047-line
`tmp/ActualNormalizationResidualConstructionScratch.lean`, frozen at
SHA-256
`ea7937a619390d398603679f32bd7eb8c6320e32cf997bbb1b922b09fd3155fc`,
passes strict checks with permitted axioms.  It constructs the arbitrary-
placement-to-canonical molecule isomorphism, the induced literal ambient
tail permutation, its exact subset and nonroot-label laws, the root-fixed
configuration equivalence, and previous-density covariance.  After these
constructions, the whole actual normalization package has one molecular
obstruction: conjugacy of the retained actual-error operator along that
generated equivalence.  Production remains deferred.  This frontier may not
be weakened back to unrelated supplied residual fields or strengthened to
covariance under every permutation `σ` when only the generated transport is
needed.

The concrete retained lift and full-flow assembly, the two equation-(5.29)
provenance proofs, actual-error operator conjugacy, remaining analytic
interfaces, and Proposition 5.12 remain outside the proved molecular core.

In this count, the canonical permutation has already been fixed to the
identity: the remaining five-field normalization residual is reduced to four
constructed physical-transport fields plus the single generated-transport
operator conjugacy.

The final integrated checkpoint passes a 9,191-job build, 535 umbrella
imports, a 536-file trust audit, a 535-module/1,020-internal-edge layer audit,
4,004 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,157 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.

## Exact actual-error normalization provenance scope

`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorNormalizationResidualProvenance.lean`
is frozen at 937 lines and 47,274 bytes with SHA-256
`e626dda3b9d5e9584e906fb1390a8c83298e53c2d9921931237eafb5a11f1c51`.
It uses two direct imports and exposes three declarations while keeping its
twenty mechanical helpers private:
`Boltzmann.HardSphere.definition538PhysicalActualErrorCanonicalNormalizationTransport`,
`Boltzmann.HardSphere.Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary`,
and
`Boltzmann.HardSphere.Definition538PhysicalActualErrorRetainedOperatorNormalizationConjugacyBoundary.toFullTailNormalizationResidualBoundary`.

The molecular content is an exact source-to-canonical Definition-3.3
isomorphism.  Its nonroot-line correspondence induces an equivalence between
the literal physical tail subtypes, and `Equiv.extendSubtype` generates the
ambient permutation.  This is not a cardinal-equivalence surrogate.  The
canonical nonroot permutation is definitionally the identity, and the
public dependent transport carries `PLift` proofs of both the literal subset
image and the pointwise physical tail-label equation.

After this construction, the molecular/operator frontier has one field:
retained actual-error operator conjugacy along the generated transport.  It
does not quantify over an arbitrary ambient permutation and does not accept
the other physical alignment fields as independent assumptions.  Given this
field, explicit sector invariance and positive/signed compatibility derive
the preceding signed-density pullback and hence the committed FullTail
normalization residual.

This scope does not prove the operator conjugacy from an aggregate identity
or cancellation.  It also does not prove canonical joint measurability, the
nonnegative norm marginal, downstream class-first covariance or infinite-`k`
estimates, the integrated regular `FullFlow`/retained-lift bridge, or
Proposition 5.12.  The production module supersedes the earlier ignored
`tmp/ActualNormalizationResidualConstructionScratch.lean`.

The final integrated checkpoint passes a 9,192-job build, 536 umbrella
imports, a 537-file trust audit, a 536-module/1,022-internal-edge layer audit,
4,007 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,160 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.

## Integrated regular supported-placement scope

`Proposition512Equation539PhysicalPaperRootRegularIntegratedSupportedPlacement.lean`
is frozen at 262 lines and SHA-256
`489f5254433fafed8a05fcee0bd86e837fa5d63dd96106a72a972a894502067c`,
with two direct imports, one public structure, one public theorem, and one
private helper.  Its public surface is
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary`
and
`Boltzmann.HardSphere.Definition539PhysicalPaperRootRegularIntegratedSupportedPlacementBoundary.to_supportedPlacementFullTail_eq_nonrootPhysical`.

The molecular scope is one supported regular physical placement at fixed
`k`.  The boundary records the integrated expression left after the
placement-local equation-(5.6) `FullFlow`, fixed-retained `L1`, exact
full-tail split/volume transport, and retained-lift/normalized-chart
coherence.  This integrated seam is the exact replacement for the earlier
unjustified pointwise complementary-flow removal.  With the literal
`truncated_eq` and `supportInjective` provenance facts, the concrete
factorized equation-(5.29) result commutes the inner tail integral and yields
the exact unweighted supported-placement equality.

This scope includes no factorial bookkeeping, cardinality-chosen transport,
permutation-orbit constancy, or aggregate cancellation.  It does not include
off-support placements, the analytic construction of the integrated seam,
Penrose commutation with an infinite `tsum`, infinite-`k` estimates, or
Proposition 5.12.

The actual-error audit remains below production.  The ignored 156-line
`tmp/ActualRetainedOperatorComplementFiberCovarianceScratch.lean`, SHA-256
`ec7793b3346b07b0ae7465d082f1ba55b2f123c2c1f37784b61c78b234a9f609`,
shows that an exact equivalence of discarded-complement fibers together with
strict error-pair-operator conjugacy is sufficient, by `tsum` reindexing, for
the retained actual-error conjugacy.  Existing source naturality supplies
neither ingredient, so the scratch records the exact obstruction and is not
part of the proved molecular core.

The final integrated checkpoint passes a 9,193-job build, 537 umbrella
imports, a 538-file trust audit, a 537-module/1,024-internal-edge layer audit,
4,009 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,162 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.
## Paper-ordered integrated FullFlow/L1 molecular scope

Three modules delimit the new molecular surface.  The 349-line
`Proposition512Equation539PhysicalPaperRootRegularIntegratedFlowDecomposition.lean`,
SHA-256
`668f585d4dd21c296a4b427fdc08ac8b796df60f24e173cce6a85232e132264f`,
has one direct import, one public structure, one public theorem, and one
private helper.  The 612-line
`Proposition512Equation539PhysicalPaperRootRegularIntegratedFullFlowL1Constructor.lean`,
SHA-256
`47e4efad7b1888a758054a76bb78812929293374ab29930fa26acb9ed40352be`,
has three direct imports, one public structure, one public theorem, and two
private helpers.  The 120-line
`ExactPenroseEquation529PhysicalFrozenComplementPresentation.lean`,
SHA-256
`d28f64c90d66f136c88a4871ea073faed4e0fc8176ddc84e19df15fbb37d3322`,
has one direct import, one public theorem, and no private declaration.

The first molecular boundary separates exactly two paper-ordered facts.
(A) `sourceIntegral_eq_iteratedChartedComplementFlow` is the complete
source-coordinate, FullFlow, retained-lift, normalization, and volume
comparison before fixed-retained L1; the complementary flow remains inside
the charted Penrose input.  (B)
`complementFlowTailIntegral_eq_unflowed` is the universal retained-coordinate
tail-integral identity after Proposition 4.5(4).  The universal retained
argument is essential because the Penrose operator probes configurations
other than its output.  The conversion theorem uses the concrete
equation-(5.29) commutation on both sides of (B), rather than assuming
continuity for an arbitrary linear operator.

The FullFlow/L1 construction surface contains exactly the fourteen fields
`truncated_eq`, `supportInjective`, `fullFlow`, `ambient`, `fullTailChart`,
`fullTailChart_measurePreserving`, `source_coordinate`, `retainedLift`,
`tailChart`, `tailChart_measurePreserving`, `retainedChart`,
`merge_eq_ambient`, `slice_integrable`, and `density_coherence`.  The theorem
uses them to produce (A), then (B), and finally the supported-placement
boundary.  The fields are exact molecular, coordinate, and analytic data;
their existence for the complete paper-root family is not asserted by this
constructor.

The frozen-complement theorem is an exact bridge for one
`Definition510Equation529RetainedBoundary`.  For arbitrary ambient `f` and
`z0`, it restricts `f` to the fiber whose complementary coordinate is the
complement of `z0`, applies the normalized bounded retained presentation at
the retained chart of `z0`, and obtains the ambient retained-boundary
artificial Penrose operator applied to `f` at `z0`.  It is stronger than a
zero-section bridge but remains local to the supplied boundary.

The remaining molecular/operator frontier is not hidden by that theorem.
(a) The quotient-level `classFirst.penroseBlock` still requires exact
arbitrary-input and arbitrary-point identification with the supplied
retained boundary's ambient operator.  (b) The bounded local presentation
still requires exact componentwise identification with
`CarrierExactFactorizedRealization.toPresentation` at the target molecule
and normalized physical chart, together with the ambient merge/fiber
coordinate laws.  Carrier equality, transport, the truncated multiplier,
and the allowed-prime multiplier all belong to (b); equation (5.15) alone
does not establish them.

This molecular scope remains restricted to a supported regular placement
at fixed `k`.  Off-support regular estimates, Penrose interchange with the
infinite `tsum`, infinite-`k` summability, and Proposition 5.12 lie outside
the current proved surface.

## Final integrated verification checkpoint

The final integrated checkpoint passes a 9,196-job build, 540 umbrella
imports, a 541-file trust audit, a 540-module/1,028-internal-edge layer audit,
4,014 axiom-audited declarations using only `Classical.choice`, `Quot.sound`,
and `propext`, 6,167 blueprint declarations, the English check on 15 files,
and the documentation-link check on 15 files and 10 local links.

The unstaged verification run passed gates 1 through 9.  Gate 10 failed only
because the expected generated umbrella and blueprint changes were not yet
staged; this is a staging-state failure, not a failure of the preceding
build or audits.  The final staged verification remains to be run.

The subsequent staged verification passed all ten gates with the same
integrated metrics above.

## Integrated support-bridge molecular scope

The 177-line
`Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1SupportBridge.lean`,
SHA-256
`35c681e467082967f96be21308079ab24d7e38a9e5a123308137ab26e5f2df80`,
has two direct imports and two public endpoints.  Its first endpoint assembles
`Definition539PhysicalPaperRootRealizedRegularSupportBridgeBoundary` from
the exact per-supported-placement FullFlow/L1 constructor boundaries.  Its
second endpoint consumes that bridge immediately with the existing
paper-root actual class-first boundary to produce the literal equation-(5.39)
`Definition512Equation539PhysicalOrbitAssemblyBoundary`.

The molecular gain is administrative but exact: canonical normalization
transport and finite flattened-orbit summability no longer need to be
resupplied at this consumer.  The analytic and summation frontier remains
visible as off-realized-support zero, classwise Penrose/`tsum` compatibility,
and permutationwise integral/`tsum` compatibility.  The actual side remains
the existing `actualClassFirst` boundary and implicit actual assembly.  The
scope includes no support coverage or cardinality replacement, orbit
constancy, aggregate cancellation, or pointwise complementary-flow removal.

The ignored 190-line
`tmp/PenroseBlockRetainedBoundarySeamScratch.lean`, SHA-256
`3f810a92d6b0fa54eb7d25e1bb005ff3e3a1346c037a01f8a5ac4eb28ed6b1ab`,
isolates seam (a) as a genuine ambient linear-operator equality quantified
over every input and output point.  It also records why equality after
composition with a discarded block cannot identify the retained operator.
The ignored 66-line `tmp/LocalGlobalPresentationSeamScratch.lean`, SHA-256
`111705e42190bc906fa09c7abd4fd460742d562786c552bf63480108fddc7ddd`,
isolates seam (b) as transport, truncated-factor, and allowed-prime-factor
component equalities.  Current APIs construct neither obstruction, so these
scratch reductions add no production molecular surface.

## Final integrated verification checkpoint

The integrated checkpoint passes a 9,197-job build, 541 umbrella imports, a
542-file trust audit, a 541-module/1,030-internal-edge layer audit, 4,016
axiom-audited declarations using only `Classical.choice`, `Quot.sound`, and
`propext`, 6,169 blueprint declarations, the English check on 15 files, and
the documentation-link check on 15 files and 10 local links.

Verification gates 1 through 9 passed.  Gate 10 reported only the expected
diff because the integrated generated files had not yet been staged.  The
staged rerun remains pending.

### Staged verification closure

On the exact nine-path staged index, `scripts/verify.sh` passed all ten gates
with exit code 0 and the same counts recorded above.  Gate 10's cleanliness
check passed.  This result supersedes the pending-staged-rerun status above.

## Concrete Penrose and analytic-majorant molecular boundary

The new concrete Penrose module
`Proposition512Equation539PhysicalRegularConcretePenroseTsum.lean` is frozen
at 259 lines and SHA-256
`c574f0209f9e309df8f2c25c9bf7258302c106865b11d707cdedb85425017ebe`.
It has two direct imports, one public theorem, and three private helpers;
strict compilation and its 8,846-job target build pass.  Its molecular scope
is exact: the legacy associated transport's universal `rawSummable` field,
applied to constant `1`, makes each complete prescribed-flow preimage fiber
finite.  The proof commutes the genuine equation-(5.35) pointwise `HasSum`
through that finite fiber, then preserves both equation-(5.29) multipliers,
the O-atom sign, and chart conjugation.  It does not expose arbitrary
`Module.End` continuity or require `supportInjective`, `truncated_eq`, or
positivity.

The analytic reduction
`Proposition512Equation538IntegralTsumMajorant.lean` is frozen at 62 lines
and SHA-256
`139cae9eb5631f7f68daad780fefbc4b0e98b7192aa15c116d82cfdc6daead7b`,
with one direct import and the single theorem
`Definition538IntegralTsumBoundary.of_norm_le`.  It transfers a genuine
`L1` majorant boundary to an almost-everywhere strongly measurable,
almost-everywhere norm-dominated target family.  Its scope ends at
constructing `Definition538IntegralTsumBoundary`; it performs no
integral/`tsum` interchange.

Consequently, the integrated FullFlow/L1 bridge is refrozen at 176 lines and
SHA-256
`0302e163c31b977d112c0e21f1dd90ef081a4a6650163dec5fcd297815ffa442`,
with three imports and its same two public names.  This freeze supersedes the
177-line SHA-256
`35c681e467082967f96be21308079ab24d7e38a9e5a123308137ab26e5f2df80`
version.  Both endpoints construct concrete `penrose_tsum` internally and
therefore omit that binder; their conclusions and all other molecular,
physical, and analytic inputs are unchanged.

The regular molecule still exposes off-realized-support target aggregate
zero and permutationwise infinite-`k` integral/`tsum` compatibility.  The
majorant constructor is sufficient only after an actual majorant,
measurability, and domination proof are supplied.  The ignored, strictly
verified 148-line `tmp/RegularOffSupportTargetZeroScratch.lean`, SHA-256
`395b94e2bfbf74470a53d0d85a8e0bf2f1c6ac195ef9fd6eb653030ace6be90d`,
reduces the other residual to `TargetKTerm != 0 -> realized source support`;
it supplies neither source coverage nor a cancellation-based termwise law.

The local/global physical-presentation seams, the infinite-`k` analytic
argument, actual-error data, and Proposition 5.12 remain beyond this
molecular increment.  Paper pages 48--49 first reorder (5.37) into (5.38)
and apply Proposition 4.5(4), together with (1.11), after tail integration
on the route to (5.39).  That context rules out reading the paper as giving
pointwise complementary-flow removal or classwise orbit constancy.

## Integrated molecular verification checkpoint

The unstaged `scripts/verify.sh` run passes gates 1 through 9 with a
9,199-job build, 543 umbrella modules, 544 trust files, a 543-module/1,034-
internal-edge import DAG, 4,018 axiom-audited declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, and 6,171 blueprint
declarations.  The English check passes on 15 files; the documentation-link
check passes on 15 files and 10 local links.  Gate 10 records the expected
generated and dependency diff before staging, so staged cleanliness remains
the final verification step for this molecular increment.

### Staged verification closure for this increment

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  Metrics remain 9,199 jobs, 543 umbrella modules, 544 trust
files, a 543-module/1,034-internal-edge import DAG, 4,018 permitted-only axiom
declarations, 6,171 blueprint declarations, English 15, and links 15 files/10
local.  Gate 10 cleanliness passes.  This supersedes the earlier pre-staging
pending note.

## Scope after majorant wiring and actual shifted-sum automation

The 111-line, two-import
`Proposition512Equation539PhysicalPaperRootIntegratedFullFlowL1MajorantSupportBridge.lean`,
SHA-256
`ac8964057ab7031e55e2ff5caa3a75714b9d479fb417877d6a42387eb8dbc774`,
has one public declaration and no private declarations.  It packages the
exact class--permutation--`k`--non-root-point majorant family into the
integrated FullFlow/L1 support bridge using a supplied genuine majorant
boundary, supplied target `AEStronglyMeasurable`, and supplied
almost-everywhere norm domination.  Its molecular scope excludes
construction of those analytic facts, leaves off-support target zero
explicit, and needs no second direct equation-(5.39) endpoint.

The 316-line, two-import
`Proposition512Equation539PhysicalRegularConcreteNormMajorant.lean`, SHA-256
`5d35b8ee221f63eabfdffd379ad12d2e0398edd6f21ec73b3a1b32f9bf174fd5`,
has two public declarations and four private declarations.  Exact
`truncated_eq` and the finite equation-(5.29) transport fiber give the
pointwise charted weighted unsigned bound for the regular target tail.  The
majorant retains the literal `|AL'(F)|` multiplier; the scope contains no
`|AL'(F)| <= 1` assumption and stops before measurability or infinite-`k`
`L1` summability.

The 391-line, three-import
`Proposition512Equation538PhysicalActualErrorAutomaticShiftedSummabilityClassFirst.lean`,
SHA-256
`3a57e6bd48da521a7204c36a5b17eea76dd500aaa530b56125c6615a57547cd4`,
has one public declaration and three private helpers.  Its boundary is the
same all-placement actual-error class-first boundary as before, except that
`shiftedProductNormSummable` is now proved rather than supplied.  The
noncircular molecular chain is canonical joint `L1`, normalization residual,
source-coherent Fubini, `assembly.nonroot_integral_tsum`, finite permutation
summation, and finite Definition-5.11 error-class summation.

Strict compilation and the respective 9,039-, 8,846-, and 8,986-job target
builds pass; the three import-only audits expose only `Classical.choice`,
`Quot.sound`, and `propext`.  Remaining regular scope boundaries are
measurability of the charted weighted majorant, its permutationwise
infinite-`k` `Definition538IntegralTsumBoundary`, and off-support
target-to-source support inclusion.  Remaining actual scope boundaries
include canonical joint measurability and norm-marginal integrability,
normalization-operator conjugacy and covariance, and the other physical
inputs.

The paper's pages 48--49 move from (5.37) to (5.38) before applying
Proposition 4.5(4) and (1.11) after tail integration toward (5.39).  This
scope contains neither pointwise complementary-flow removal nor orbit
constancy.  Broader physical-presentation seams and Proposition 5.12 remain
open.

## Integrated molecular verification checkpoint for this increment

The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,202
build jobs, 546 umbrella modules, 547 trust files, a 546-module/1,041-
internal-edge import DAG, 4,022 axiom-audited declarations using only
`Classical.choice`, `Quot.sound`, and `propext`, and 6,175 blueprint
declarations.  The English check passes on 15 files, and the
documentation-link check passes on 15 files and 10 local links.  Gate 10
records the expected generated/dependency diff in the unstaged tree; the
exact staged check remains pending.  The concrete norm-majorant surface
remains two public and four private declarations.

### Staged molecular verification closure

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  Metrics remain 9,202 jobs, 546 umbrella modules, 547 trust
files, a 546-module/1,041-internal-edge import DAG, 4,022 permitted-only
axiom declarations, 6,175 blueprint declarations, English 15, and links 15
files/10 local.  Gate 10 cleanliness passes, superseding the pre-staging
pending note.  The concrete norm-majorant surface remains two public and
four private declarations.

## Current molecular scope: measurable slicing, majorant reduction, and actual normalization

`Proposition512Equation539PhysicalRegularConcreteMajorantMeasurability.lean`
is frozen at 168 lines and SHA-256
`db27aee0ca2e8078533f00a55631362d3149f2b8ed1874f3553231f66cc89d6a`,
with one import, one public theorem, and two private coordinate lemmas.  Its
molecular content is only the measurable finite-coordinate chart and
fixed-root assembly: genuine measurability of the literal full canonical
signed Penrose output descends to almost-everywhere strong measurability of
the selected non-root tail summand.  It neither supplies full-operator
measurability nor pulls an ambient almost-everywhere statement through the
lower-dimensional root slice.

`Proposition512Equation539PhysicalRegularConcreteMajorantIntegralTsum.lean`
is frozen at 86 lines and SHA-256
`4142f125a764d40e67f2176af15a6ffc6d03251eb2e6658a56723e128d9b3fb7`,
with two imports, one public theorem, and no private declarations.  Its scope
is the exact implication from a supplied weighted-majorant infinite-`k`
boundary, supplied target measurability, and exact `truncated_eq` to the
signed tail's `Definition538IntegralTsumBoundary`.  It does not prove the
majorant boundary, any unsigned-operator output `L1` property, chart `L1`
transport, support coverage, or equation (5.39).

`Proposition512Equation538PhysicalActualErrorOperatorConjugacyClassFirst.lean`
is frozen at 153 lines and SHA-256
`d2c2888c8b517e80810c0997e241f41874b5294ecaffb605c55d3c0e93627366`,
with two imports, one public theorem, and no private declarations.  For every
existing actual-error placement, the generated normalization transport has
identity canonical permutation.  Retained-operator conjugacy, preceding-
sector permutation invariance, and positive/signed compatibility therefore
construct the full-tail normalization residual used by the existing
class-first theorem.  This scope does not prove the operator conjugacy or the
existence of a placement for an arbitrary admissible subset.

Owner-local strict trust-zero, warnings-as-errors, and `autoImplicit = false`
checks pass.  The three target builds pass at 8,847, 8,848, and 8,989 jobs in
the order above; import-only audits use exactly `Classical.choice`,
`Quot.sound`, and `propext`, with no private leak.  Forbidden-token and
whitespace checks are clean.  These are frozen module gates rather than
final integrated-project metrics.

The remaining regular molecular boundary is threefold: construct the genuine
weighted-majorant infinite-`k` boundary, prove measurability of the complete
literal signed Penrose output, and establish off-realized-support
target-to-source support inclusion.  The actual molecular boundary still
contains support-based all-subset placement coverage, aggregate covariance,
canonical joint measurability and norm-marginal integrability, and the
retained-operator conjugacy seam.  The full physical presentation and final
Proposition 5.12 closure remain beyond this checkpoint.

The source order is unchanged.  Locked PDF page 35 gives Proposition 4.5(4)
as an integral-preservation statement.  On pages 48--49, (5.37) is reordered
to (5.38) and tail integration occurs before Proposition 4.5(4) and (1.11)
are used toward (5.39).  The molecular layer claims neither pointwise flow
removal nor orbit constancy.

## Integrated molecular verification checkpoint

The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,205
build jobs, 549 umbrella modules, 550 trust files, a 549-module/1,046-
internal-edge import DAG, 4,025 permitted-only axiom declarations, and 6,178
blueprint declarations.  The English check passes on 15 files, and the
documentation-link check passes on 15 files and 10 local links.  Gate 10
records the expected pre-staging generated/dependency diff; exact staged
cleanliness remains pending.

### Staged molecular verification closure

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  Metrics are unchanged: 9,205 build jobs, 549 umbrella
modules, 550 trust files, a 549-module/1,046-internal-edge import DAG, 4,025
permitted-only axiom declarations, 6,178 blueprint declarations, English 15,
and links 15 files/10 local.  Gate 10 cleanliness passes and supersedes the
pre-staging pending note above.

## Current molecular scope: supported tail placement and identity full-tail L1

`Proposition512Equation538PhysicalActualErrorTailPlacementCoverage.lean` is
frozen at 374 lines and SHA-256
`e299c78967f8dd984a5b71b3bb8d187d6ef0896a7ddb9401b61d2b1d5f48e07e`,
with two imports, two public declarations, and five private lemmas.  Its
molecular content is an exact relabeling construction.  Physical support,
the nonroot particle-count bound, and an admissible tail subset select a
root-fixed finite-subset equivalence, extend it to natural-number labels,
and postcompose the chosen normalized representative's labels.  Molecule
data, exact-error status, and the no-link condition remain unchanged; the
resulting representative lies over the same Definition-5.11 class and has
the requested nonroot subset.

The result is packaged as a
`Definition510Equation517PhysicalRetainedRepresentative`, giving a literal
carrier and explicit Definition-3.3 strict-retained bridge before its base
fiber is exposed.  The finite equivalence is noncanonical and supports only
this representative-existence conclusion.  In particular, it does not
transport the Penrose operator, densities, sources, integrals, or orbits and
does not prove retained-operator or subset covariance.

`Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1ClassFirst.lean`
is frozen at 319 lines and SHA-256
`34968f7028625a1fe43b22d91b3d6ede07a69106d25880a3633ebbb6b54c9e6b`,
with one import, one public theorem, and one private lemma.  Its molecular
reduction is from `Integrable` of the identity canonical full-tail source
term, quantified by class, physical support, and `k`, to the earlier
class-first boundary.  Exact retained-operator normalization transports that
single input to every canonical placement; the measure-preserving
configuration head-tail split then supplies joint `AEStronglyMeasurable` and
integrability of the norm marginal.

The module does not create the identity full-tail `L1` input.  Fixed-head
tail slices and the nonroot integral-`tsum` boundary are insufficient, and
source-coherent Fubini assumes the needed full-tail integrability.  Operator
conjugacy, sector invariance, positive/signed compatibility, and
support-conditional subset covariance remain premises.

Owner-local gates pass: strict validation and the 8,949/8,949 target build
for placement coverage; strict validation, the 8,990/8,990 target build, and
the independent static semantic check for identity full-tail `L1`.
Permitted-axiom checks pass, with the identity module's import-only surface
exactly `Classical.choice`, `Quot.sound`, and `propext`.  These are not final
integrated metrics.

The ignored 132-line measurability scratch, SHA-256
`28c6ed7bcea4d8611cb5750736cd6121e0910e8b1f0c3b56c000f307c73b6982`,
isolates the missing molecular measurable structure: a countable measurable
finite-branch realization suffices for a pointwise measurable modified-flow
operator, but the current interfaces do not supply measurable branches or
associated indicators, and an explicit initial-set model makes the indicator
nonmeasurable.  Almost-everywhere ambient data do not repair the fixed-root
restriction.

The molecular frontier is therefore covariance for the now-existing
supported representatives, retained-operator conjugacy, identity-canonical
full-tail `L1`, full signed-output measurability, the weighted-majorant
infinite-`k` and off-support bounds, the remaining physical presentation,
and Proposition 5.12.  No final metrics are recorded in this checkpoint.

## Addendum: molecular subset covariance closure

`Proposition512Equation538PhysicalActualErrorIdentityCanonicalFullTailL1SubsetCovarianceClassFirst.lean`
is frozen at 503 lines and 24,844 bytes, SHA-256
`da129743deca0f35797288e42c44e1ad4d162daa25bc2bbb78010efbf65b8e4b`,
with two imports, two public theorems, and three private lemmas.  For every
supported admissible subset, the coverage carrier supplies a placement,
retained-operator conjugacy and measure-preserving relabeling transport its
signed source integral to the identity-canonical placement, and exact
factorial-orbit collapse equates the two aggregate subset sums.  The
class-first theorem consumes this constructed covariance when an assembly is
provided, so covariance is no longer an independent binder there.

The noncanonical subset equivalence still proves representative existence
only; it supplies no molecular operator covariance.  Identity-canonical
full-tail `L1`, retained-operator conjugacy, sector invariance,
positive/signed compatibility, and assembly remain explicit.  The ignored
132-line measurability scratch at SHA-256
`28c6ed7bcea4d8611cb5750736cd6121e0910e8b1f0c3b56c000f307c73b6982`
remains the full signed-output measurability blocker, and Proposition 5.12
and the broader analytic and physical seams remain open.

Strict validation, the 8,992/8,992 target build, the axiom audits for both
public theorems, each restricted to `Classical.choice`, `Quot.sound`, and
`propext`, and the independent semantic audit pass.  No final integrated
metrics are recorded.

## Integrated molecular verification checkpoint

The unstaged `scripts/verify.sh` run passes gates 1 through 9 with 9,208
build jobs, 552 umbrella modules, 553 trust files, a 552-module/1,051-
internal-edge import DAG, 4,030 axiom-audited declarations restricted to
`Classical.choice`, `Quot.sound`, and `propext`, and 6,183 blueprint
declarations.  The English check passes on 15 files, and the documentation-
link check passes on 15 files and 10 local links.  Gate 9 explicitly skips
because `Examples` is absent.  Gate 10 reports the expected generated and
dependency diff before staging; exact staged cleanliness remains pending.

### Staged molecular closure and coverage freeze correction

Following the coverage EOF-hygiene correction, the final freeze of
`Proposition512Equation538PhysicalActualErrorTailPlacementCoverage.lean` is
374 lines and 17,188 bytes, SHA-256
`e299c78967f8dd984a5b71b3bb8d187d6ef0896a7ddb9401b61d2b1d5f48e07e`.
This replaces every earlier 375-line/
`ad4620bae8d263231425349ca2305bec43afd126c356b653fd443e183e176ce0`
molecular record.

The exact 11-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  Metrics remain 9,208 jobs, 552 umbrella modules, 553 trust
files, a 552-module/1,051-internal-edge import DAG, 4,030 permitted-only axiom
declarations, 6,183 blueprint declarations, English 15, and links 15
files/10 local.  Gate 9 explicitly skips because `Examples` is absent, and
gate 10 is clean.  This closure supersedes the pending staged-cleanliness
note above.

## First-layer actual-error molecular scope and open seams

The 110-line, 5,121-byte
`Proposition512Equation538PhysicalActualErrorFirstLayerClassFirst.lean`,
SHA-256
`be3961bd1b0a1dc1aa48aef3ad4530d9a55f4704dcc8f2246a0ea0421dc843e9`,
has one direct import, one public theorem, and no private declaration.  Its
molecular specialization is exactly the first positive layer, expressed by
`i.1 = 0` (`i.val = 0`).  The initial density supplies previous-sector
permutation invariance there.  The theorem does not enlarge molecular
covariance: identity-canonical full-tail `L1`, retained-operator
normalization conjugacy, and positive/signed compatibility remain explicit.

The analytic carrier gap is frozen in the ignored 123-line
`tmp/PhysicalActualErrorIdentityCanonicalFullTailL1Audit.lean`, SHA-256
`371e4d3820b0cd2b69f1290756f0cc0b6424e17a65dbab506db981e01fd10a58`.
The assembly supplies integrability only after fixing the complete nonroot
head.  Its signed marginal integral cannot be promoted to the integral of
the pointwise norm, and the algebraic retained operators carry no joint
product-space measurability field.

The operator carrier gap remains the ignored 156-line
`tmp/ActualRetainedOperatorComplementFiberCovarianceScratch.lean`, SHA-256
`ec7793b3346b07b0ae7465d082f1ba55b2f123c2c1f37784b61c78b234a9f609`.
It requires an honest equivalence of discarded-complement fibers and
conjugacy of each associated strict physical error-pair operator.  These data
close the retained operator by exact `tsum` reindexing, but molecule/source
naturality currently constructs neither one.

Strict owner validation, the 8,993/8,993 target build, permitted axioms only
(`Classical.choice`, `Quot.sound`, and `propext`), and an independent audit
pass.  Molecular arguments must retain the pages-48--49 order: exact tail
transport and genuine integration, then Proposition 4.5(4) at integrated
`L1` level, then equation (1.11).  No pointwise flow removal or aggregate
cancellation lies in the proved scope, and no final integrated metrics are
recorded.

### Exact staged-index molecular closure

The exact nine-path staged index passes `scripts/verify.sh` 10/10 with exit
code 0.  The integrated result contains 9,209 build jobs, 553 umbrella
modules, 554 trust files, a 553-module/1,052-internal-edge DAG, 4,031 audited
declarations whose only axioms are `Classical.choice`, `Quot.sound`, and
`propext`, and 6,184 blueprint declarations.  English passes on 15 files and
links pass on 15 files/10 local links.  Gate 9 explicitly skips the absent
`Examples` tree, while gate 10 is clean.  This is the final molecular closure
for the exact staged index.

## Compatibility, full-product, and equivariance scope checkpoint

The molecular interface now has three additional frozen source facts.

- `Proposition512Equation48PositiveSignedCompatibilityProvenance.lean` is
  frozen at 182 lines/8,043 bytes with SHA-256
  `771903464260548d465b98879fdc46b19ef6222d0a91729b74ab65cec7d12414`.
  It has one import, one public theorem, and four private mechanics; its
  8,697/8,697 target and permitted-axiom audit pass.  Positive/signed
  compatibility is generated before the molecule expansion from concrete
  Definition-4.8 initial finiteness and flow-fiber summability.  It is not an
  additional molecule-covariance assumption.
- `Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability.lean`
  is frozen at 218 lines/10,661 bytes with SHA-256
  `1fea35406667f535ef8014b6842dbd416d37c82cbda78635785b025536e4b724`.
  It has one import, three public theorems, and no private declaration.  On
  the literal complete tail carrier, source `AEStronglyMeasurable` and an
  integrable unsigned full-product majorant imply identity-canonical
  full-tail `L1`; supported paper-root data can supply the exact `O1`
  domination.  The module supplies neither analytic premise and sums over no
  molecule classes, subsets, placements, or tail counts.
- `Proposition512Equation538PhysicalActualErrorPermutationEquivariantClassFirst.lean`
  is frozen at 184 lines/9,140 bytes with SHA-256
  `3f50ea078526b79eb17d2c699e58cfb853a129987b07ede05c456c8b214807e2`.
  It has three imports, two public theorems, and no private declaration; its
  8,995/8,995 target and permitted-axiom audit pass.  General truncated-flow
  equivariance supplies the previous-sector symmetry needed by normalization,
  while the first layer obtains it from the equation-(1.7) initial density.
  Compatibility is automatic in both endpoints.  Identity-canonical
  full-tail `L1` and retained-operator conjugacy remain unchanged.

The molecular carrier gap remains exact.  Current naturality constructs
neither an equivalence of the genuine discarded-complement fibers nor
conjugacy of their paired strict actual-error operators.  Cardinal equality
is not a substitute, and aggregate class identities cannot be read
termwise.  Independently, fixed-head tail `L1` cannot supply product-space
source measurability or an integrable pointwise-norm majorant.

Arguments using these sources must preserve the pages-48--49 order: exact
tail relabeling and integration, Proposition 4.5(4) only at integrated `L1`,
then equation (1.11).  No pointwise complementary-flow removal, cancellation,
or completed Proposition-5.12 claim is in molecular scope.  This checkpoint
contains no new final integrated metrics.

### Full-product majorant final-byte correction

The authoritative molecular-scope freeze for
`Proposition512Equation538PhysicalActualErrorFullProductMajorantIntegrability.lean`
is 219 lines and 10,752 bytes, SHA-256
`691bf853efc847912bafa4c7a2d3998855c661dcb9a4857a6744536d4ab9c4e3`,
with two direct imports, three public theorems, and no private declaration.
The exact owner import
`ExactPenrosePhysicalEquation517PaperRootSupportedFactorization` has been
restored.  Root strict validation passes, the 8,953/8,953 target passes, and
the axiom audit contains only `Classical.choice`, `Quot.sound`, and `propext`.
This supersedes the earlier `1fea35406667f535ef8014b6842dbd416d37c82cbda78635785b025536e4b724`,
218-line, 10,661-byte, one-import record above.  Molecular scope and nonclaims
are unchanged.  This correction records no integrated metrics.

### Exact 11-path staged-index integrated closure

On the exact 11-path staged index, `scripts/verify.sh` passes all ten gates
with exit code 0.  The final integrated counts are 9,212 build jobs, 556
umbrella modules, 557 trust-audited files, a 556-module/1,058-internal-edge
import DAG, 4,037 audited declarations depending only on
`Classical.choice`, `Quot.sound`, and `propext`, and 6,190 blueprint
declarations.  The English check passes on 15 files and the documentation-
link check passes on 15 files and 10 local links.  Gate 9 explicitly skips
because `Examples` is absent, and gate 10 is clean.

For this closure, the authoritative full-product-majorant molecular freeze
is SHA-256
`691bf853efc847912bafa4c7a2d3998855c661dcb9a4857a6744536d4ab9c4e3`,
219 lines, 10,752 bytes, and two direct imports.  This is the final integrated
molecular closure of the exact 11-path staged index.

## Automatic compatibility and identity-majorant molecular scope

The current molecular boundary is frozen by three sources.

- `Proposition512Equation538PhysicalActualErrorPaperRootPostL1AutomaticPositiveSigned.lean`
  has 83 lines and 3,704 bytes, SHA-256
  `9150a99b4c09a6cb025976f6bc98f4050359a3ffad998378845b6ac48119e54e`,
  two imports, two public theorems, and no private declaration.  It generates
  positive/signed compatibility from the Definition-4.8 data at the fine and
  coarse paper-root post-`L1` projections.  This is not a molecular
  covariance theorem and creates no support, full-flow, bridge, chart, or
  integrability datum.
- `Proposition512Equation539PhysicalPaperRootAutomaticPositiveSignedStrictClosure.lean`
  has 67 lines and 3,291 bytes, SHA-256
  `d2024b8261867fb562684c74126a070da0ed5b18e921ddc6088afa477f3739d6`,
  two imports, one public theorem, and no private declaration.  It removes
  only the independent compatibility binder from the strict equation-(5.39)
  composition.  Both molecular source bridges and upper integrability remain
  exactly typed inputs.
- `Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorant.lean`
  has 519 lines and 24,790 bytes, SHA-256
  `22e866f1660ad4dffebd4f9c011f5335b547394f31cac5d7863c39b4c12491c3`,
  two imports, three public declarations, and eleven private mechanics.  Its
  molecular transport is exact: the identity anchor is normalized and has
  no links; its Definition-5.11 particle count equals the representative
  line count; and the two ambient carriers are propositionally equal.  The
  identity placement and paper-root retained representatives are identified
  only in the existing all-physical-label-preserving quotient.  The source
  operator and supported majorant are transported in the same direction, so
  the resulting `O1` statement changes neither the operator nor its density.

Strict validation and the respective 8,945/8,945, 9,018/9,018, and
8,965/8,965 target builds pass.  Import-only axiom checks expose only
`Classical.choice`, `Quot.sound`, and `propext`; import, private-name,
forbidden-token, and independent semantic audits also pass.  These are
source-freeze gates, not integrated metrics.

The majorant theorem does not manufacture product-space measurability or
`L1`; it reduces the identity-canonical full-tail obligation to the literal
source `AEStronglyMeasurable` proof and integrability of one exact majorant
pullback.  Molecular normalization still has the independent retained
actual-error operator-conjugacy seam: an honest equivalence of the genuine
discarded-complement fibers and conjugacy of their paired strict operators
must be supplied.  Cardinality alone, representative existence, or aggregate
equality cannot replace this datum.

The regular branch remains outside the proved core where its source bridge
still asks for permutationwise integral--`tsum` control and the independent
off-support target-zero implication.  Existing aggregate zero statements
may contain cancellation and cannot yield a termwise support theorem.  The
remaining regular and actual physical/analytic inputs and Proposition 5.12
therefore stay conditional.

The molecular use order is locked to paper pages 48--49: exact tail
relabeling and integration first, Proposition 4.5(4) only for the integrated
`L1` expression, and equation (1.11) only afterward for the factorial tail
series.  No pointwise complementary-flow removal, orbit constancy, signed
cancellation, or aggregate-to-termwise inference lies in the frozen scope.
Final integrated metrics await root verification.

### Exact 11-path staged-index molecular closure

The exact 11-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  The authoritative integrated molecular counts are 9,215 build
jobs, 559 umbrella modules, 560 trust-audited files, a 559-module/1,064-
internal-edge import DAG, 4,043 audited declarations restricted to
`Classical.choice`, `Quot.sound`, and `propext`, and 6,196 blueprint
declarations.  The English check passes on 15 files, and documentation links
pass on 15 files and 10 local links.  Gate 9 skips because `Examples` is
absent, and gate 10 is clean.  This is the final integrated molecular closure
for the exact staged index and supersedes the pending verification note
above; it does not enlarge the proved molecular scope.

### Root-fixed discarded-complement carrier and majorant `L1` checkpoint

The production analytic side now has two exact freezes.
`Proposition512Equation538PhysicalActualErrorPaperRootMajorantJointIntegrability.lean`
is 451 lines/21,593 bytes, SHA-256
`f4d647e66e0e258237b9c2f2bb493700e9019b05580cb0f414d587142d5edaa5`,
with two imports, three public theorems, and two private sigma-finiteness
instances.  It obtains full product integrability for the zero-extended,
realized supported, or sector paper-root majorant from genuinely joint
`AEStronglyMeasurable` and the exact available norm control.  The sector route
uses the nonnegative reciprocal-factorial `HasSum` and equation-(5.32) upper
integrability, with no cancellation.

`Proposition512Equation538PhysicalActualErrorPaperRootMajorantClassFirst.lean`
is 239 lines/11,759 bytes, SHA-256
`bf236d596caaa7853f3ed31ddf622865295645a6d7de0df98aca0908b015cdd7`,
with two imports, two public theorems, and no private declaration.  It threads
the exact identity-canonical majorant `L1` family into the existing
permutation-equivariant or first-positive-layer class-first constructors.
The physical class, subset, placement, tail count, source operator, and
supported majorant are unchanged.  Source measurability, majorant
integrability, and retained-operator conjugacy remain explicit families.

Strict source checks, target builds, import-only permitted-axiom probes,
surface/import checks, and independent semantic audits pass.  The public
axiom surface is restricted to `Classical.choice`, `Quot.sound`, and
`propext`.  Integrated metrics are deferred to the exact staged-index root
run.

The authoritative carrier-only result remains the ignored
`tmp/RetainedComplementFiberCarrierRelabelScratch.lean`, frozen at 880 lines
and 38,824 bytes, SHA-256
`65ccb3ae2d0cc02a4f9ed0d51299101adf86869eb1cc0f6f836282149b69e6ce`,
with a passing strict audit.  Its root-fixed tail permutation is constructed
simultaneously on `Fin (s+n)`, the paper's one-based particle labels, and the
natural physical-label carrier; it fixes the initial root segment and
preserves the full ambient interval.  Relabeling preserves the exact
physical regular and error predicates.  It descends to equivalences on the
physical pair and retained quotients, restricts to regular/error subtypes,
commutes with both pair-to-retained projections, and therefore induces exact
equivalences between the genuine discarded-complement fibers.

That scratch changes no theorem-library surface because all declarations are
private.  Production still requires a public generic root-fixed relabeling
API, pair and retained equivalences, projection laws, discarded-complement-
fiber equivalences, and a theorem identifying the relabeled target with the
required arbitrary or normalized placement.  The carrier square alone says
nothing about covariance of the strict physical error-pair operators;
operator covariance must be proved pair by pair and remains the independent
molecular seam.

Joint `AEStronglyMeasurable` is likewise independent of the carrier
equivalences and is the minimal analytic seam for the new product-
integrability result.  No cardinality-only identification, orbit constancy,
pointwise complementary-flow removal, root integration, or tail/error-class
summation has been introduced.  The locked sequence is still equation (5.38)
after exact tail reordering and integration, then Proposition 4.5(4) at the
integrated `L1` level, then equation (1.11) toward equation (5.39).
Proposition 5.12 remains open.

### Exact 10-path staged-index joint-majorant molecular closure

The exact 10-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  Its authoritative integrated molecular counts are 9,217 build
jobs, 561 umbrella modules, 562 trust-audited files, a 561-module/1,068-
internal-edge import DAG, 4,048 audited declarations restricted to
`Classical.choice`, `Quot.sound`, and `propext`, and 6,201 blueprint
declarations.  The English check passes on 15 files, and documentation links
pass on 15 files and 10 local links.  Gate 9 skips because `Examples` is
absent; gate 10 is clean.

The authoritative production freeze of the joint-integrability module is
451 lines/21,593 bytes, SHA-256
`f4d647e66e0e258237b9c2f2bb493700e9019b05580cb0f414d587142d5edaa5`.
Root exact-byte strict validation passes.  Its proof content is byte-for-byte
unchanged; only the EOF empty line was removed.  This supersedes all earlier
references to SHA-256
`2ec1ecacfeb86a09573b5381082b4e9da97f038e3a0b026383c54ac1b555af65`
and 452 lines/21,594 bytes.  This formatting correction does not enlarge the
proved molecular scope: the public carrier API, target characterization,
pairwise operator covariance, and Proposition 5.12 remain open as recorded
above.

### Frozen joint charts and public retained-carrier scope

Three authoritative owner-local freezes now replace the preceding open
carrier-API and identity-majorant-transport notes.  Integrated metrics are
not yet claimed.

`Proposition512Equation538PhysicalActualErrorPaperRootJointMeasurability.lean`
is 301 lines/14,928 bytes with SHA-256
`614a3c88ff51846ae238a77b5326940c2e6dddb653ed6960f36cc61895a12a14`,
two imports, four public theorems, and two private coordinate lemmas.  The
finite realized error fiber gives exact finite sums for both the retained
source and its supported majorant.  Termwise full-output `Measurable`
therefore descends through the fixed-root molecule assembly and exact
head-tail coordinates to joint `AEStronglyMeasurable`.  No molecular
regularity statement is used to manufacture the termwise premise.

`Proposition512Equation538PhysicalActualErrorIdentityCanonicalPaperRootMajorantJointTransport.lean`
is 537 lines/25,541 bytes with SHA-256
`2677332ccf7896050e72d1aa3f732569f5c92a414270041603f23179647319c3`,
three imports, one public theorem, and six private mechanics.  It pulls the
zero-boundary supported-majorant joint `L1` result back through the
measure-preserving normalized nonroot chart, head-tail split, and finite
particle-count/line-count cast.  The pointwise root/nonroot/discarded square
proves that the target is exactly the literal identity-canonical majorant on
the original full-tail volume, with the unchanged absolute-value density.
Joint measurability is still supplied, not inferred from slices.

`Proposition512Equation538PhysicalRetainedComplementFiberCarrierRelabel.lean`
is 1,248 lines/59,401 bytes with SHA-256
`83f06675661b5ad92c5a80a69165e55f12c6b999dcc343914f9ba39916622bf7`,
two imports, 21 public declarations, and 36 private mechanics.  Its public
carrier surface consists of the generic root-fixed permutations on zero-
based, one-based, and natural labels; their symmetry and root/tail laws; the
two Definition-5.37 bridges; regular/error pair and retained quotient
equivalences; complete component-label target characterizations; commuting
pair-to-retained projections; and induced regular/error genuine complement-
fiber equivalences.  These use actual molecule-data isomorphisms and quotient
soundness, not a cardinality-only replacement.

All owner-local strict, target, import-only surface, permitted-axiom,
private-surface, forbidden-token, and independent semantic gates pass.  The
new carrier API still proves no covariance for any physical pair operator.
Per-branch output measurability, literal-source joint measurability or exact
transport, and pairwise operator covariance remain independent.  The
pages-48--49 sequence is unchanged: equation (5.38) follows exact transport
and integration; Proposition 4.5(4) acts only at integrated `L1`; equation
(1.11) acts afterward on the factorial series toward equation (5.39).
Proposition 5.12 remains open.

### Exact 11-path staged-index molecular closure

The exact 11-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  Its authoritative integrated molecular counts are 9,220 build
jobs, 564 umbrella modules, 565 trust-audited files, a 564-module/1,075-
internal-edge import DAG, 4,074 audited declarations restricted to
`Classical.choice`, `Quot.sound`, and `propext`, and 6,227 blueprint
declarations.  English passes on 15 files, and documentation links pass on
15 files and 10 local links.  Gate 9 skips because `Examples` is absent, and
gate 10 is clean.  This closes the pending integrated-metric note above.

The identity-canonical joint-transport production freeze is finally 537
lines/25,541 bytes, SHA-256
`2677332ccf7896050e72d1aa3f732569f5c92a414270041603f23179647319c3`.
Root exact-byte strict validation passes.  Only the EOF empty line was
removed from the provisional 538-line/25,542-byte SHA-256
`655799e4e8da4c1d114365b8b0378ab39bc794bbfa2a318fc919412c9c51f40c`,
so its molecular theorem and proof bytes are unchanged.  The production
joint-measurability and retained-carrier hashes remain
`614a3c88ff51846ae238a77b5326940c2e6dddb653ed6960f36cc61895a12a14`
and
`83f06675661b5ad92c5a80a69165e55f12c6b999dcc343914f9ba39916622bf7`.
No extra molecular covariance follows: per-branch measurability, literal
source transport, pairwise operator covariance, and Proposition 5.12 remain
the active frontier.

### Genuine-fiber covariance reduction and analytic branch scope

`Proposition512Equation538PhysicalActualErrorPairOperatorCovariance.lean` is
authoritatively frozen at 457 lines/21,536 bytes, SHA-256
`40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`,
with two imports, four public declarations, and four private mechanics.  The
new molecular fact is the genuine canonical-to-placement discarded-
complement-fiber equivalence derived from the public root-fixed carrier
relabeling.  A supplied coordinate conjugacy for each strict equation-(5.26)
pair operator then reindexes to retained-operator normalization conjugacy.
This is a sufficient boundary only: no molecular isomorphism, quotient
identity, or aggregate operator equality proves the pairwise covariance
field.

`Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurabilityProvenance.lean`
is frozen at 134 lines/6,309 bytes, SHA-256
`8bfc09d37700d6eca9a31b8d07e2f211dc4ba67934b40b3e6ff799fb63608418`,
with one import, two public theorems, and no private declarations.  Its exact
molecular provenance identifies the genuine realized branch with the unique
selected reconstructed created operator.  Class-local measurability may be
transported from one equation-(5.25) representative of that physical class;
the representative's analytic measurability is outside the carrier scope.

`Proposition512Equation538PhysicalActualErrorFiniteBranchMeasurableClassFirst.lean`
is frozen at 1,326 lines/65,141 bytes, SHA-256
`77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`,
with three imports, four public theorems, and 13 private mechanics.  It keeps
the molecule, fixed root, retained and discarded tail blocks, finite casts,
and identity-canonical normalization literal while transporting finite
branch measurability to source/majorant joint measurability.  The source
becomes full-tail `AEStronglyMeasurable`; the zero-boundary majorant becomes
the exact product `L1` input; and the general and first-layer class-first
surfaces follow.  Actual and majorant branch measurability,
`operatorConjugacy`, and `zeroBoundary` remain inputs.

The generic
`tmp/PhysicalActualErrorFiniteBranchMeasurabilityLowerSeam.lean` scratch is
ignored, not production.  It is 343 lines/16,571 bytes, SHA-256
`4b60bf7527547de52f0f7f782cf7d197950ca88438ee19e42b173852165ce283`.
It exposes the still-missing measurable finite inverse-branch presentation,
truncated indicator, allowed/noninteraction multiplier, and preceding signed
density.  The abstract majorant blocks also lack the explicit concrete
flow-factor representation bridge required by the project rules.

Page 44's equation-(5.25)-to-(5.26) one-to-one pair is respected, and Remark
5.13 forbids treating the Penrose term as constant over a class.  The
pages-48--49 order remains equation (5.38), integrated `L1` and Proposition
4.5(4), then equation (1.11) toward equation (5.39).  Regular off-support,
signed-Penrose, infinite-tail, and outer assembly obligations remain outside
this molecular increment.  Proposition 5.12 remains open.  No final
integrated metric is claimed in this source-freeze note.

Owner-local strict trust-zero and warnings-as-errors builds, target builds,
import-only public-surface and permitted-axiom probes, private-surface checks,
and forbidden-token and whitespace checks pass for all three production
freezes.  These checks enlarge neither the carrier scope nor the theorem
conclusions recorded above.

### Exact 11-path staged-index molecular closure

The exact 11-path staged index passes all ten `scripts/verify.sh` gates with
exit code 0.  Its authoritative integrated molecular counts are 9,223 build
jobs, 567 umbrella modules, 568 trust-audited files, a 567-module/1,081-
internal-edge import DAG, 4,084 audited declarations restricted to
`Classical.choice`, `Quot.sound`, and `propext`, and 6,237 blueprint
declarations.  English passes on 15 files, and documentation links pass on
15 files and 10 local links.  Gate 9 has the expected `Examples`-absent skip,
and gate 10 is clean.  This supersedes the pending source-only metrics note.

The pair-operator covariance reduction, finite-branch provenance, and
finite-branch measurable class-first molecular sources retain SHA-256
`40edee0a5239122bd30d60d2eb13a79d9c75707366e450dbd1510041d7d89bb0`,
`8bfc09d37700d6eca9a31b8d07e2f211dc4ba67934b40b3e6ff799fb63608418`,
and
`77046e5c4ae0e0a12779d74a402c38585a28da528642695a7b9e52e5d293cea3`.
No extra molecular conclusion follows from integrated verification: actual
and majorant branch measurability, strict pair covariance, and
`zeroBoundary` remain independent seams.  Proposition 5.12 remains open.

### Selected-branch and fixed-tail molecular boundary checkpoint

`Proposition512Equation538PhysicalActualErrorSelectedRawBranchMeasurability.lean`
is authoritatively frozen at 407 lines/20,198 bytes, SHA-256
`28a41540150212ecaedcd9db14dceafc7a7b9fe2b6247996e9c7037bd3782fff`,
with one necessary import, eight public declarations, and no private
declarations.  Its finite inverse-branch presentation is an explicit,
multiplicity-preserving equivalence with the exact flow-preimage carrier;
it is not a claim that molecule geometry supplies such a presentation.
Given that presentation, the truncated molecule indicator, reconstructed
`A_L(F)` multiplier, and full `Measurable` density, the exact equation-(5.25)
fiber sum is measurable.  The equation-(5.26) range equivalence then reduces
the realized branch to the canonical `Quotient.out` representative.  At the
first positive layer only, the preceding density input is discharged from
the equation-(1.7) initial density.  Constructing inverse branches and the
two molecular multipliers remains outside this source.

`Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst.lean`
is authoritatively frozen at 1,443 lines/71,793 bytes, SHA-256
`f4a28c6f68418f02471413cc1687be13936e62084c33508cde2f5cb0ef150c72`,
with one necessary import, four public theorems, ten private mechanics, and
no structure.  It preserves the literal normalized molecule, fixed paper
root, nonroot configuration, head-tail split, and particle-count cast while
transporting fixed-`k` majorant joint integrability to the identity-
canonical full-tail carrier.  The primitive upper-integrable family and
joint `AEStronglyMeasurable` close this fixed-tail input and remove
`zeroBoundary` from the general and first-layer class-first surfaces.
Actual- and majorant-branch measurability and `operatorConjugacy` are still
external; the general surface still has dynamics equivariance.  No cross-
`k` `majorant_nonroot_l1`, zero-extension compatibility, or abstract-
majorant off-support theorem follows.

The ignored lower audit
`tmp/PhysicalActualErrorCreatedRangeCovarianceLowerSeam.lean` is frozen at
574 lines/28,325 bytes, SHA-256
`c54b3a62ade4652312d554d898c9b6177725e8bf0cf10f95fb710e227589d6c6`.
It identifies, but does not inhabit, the exact molecular package needed for
strict pair covariance: (A) an error-created-class relabeling equivalence,
chosen raw representatives, and exact quotient-class equalities; (B) the
equation-(5.26) forward-map square; and (C) covariance of the prescribed
flow map, truncated indicator, reconstructed `A_L(F)` multiplier, and the
sign-carrying molecule data.  These data suffice even off the realized
range because both pair operators then reduce to zero.

The remaining molecular blocker is order, not cardinality.  Definition
5.7(2c) transports the operator only along relabelings that preserve label
order inside each component.  The arbitrary root-fixed tail permutation in
equation-(5.37) normalization is not presently known to preserve that order
on the chosen created representatives.  Physical isomorphism, quotient
equality, root fixation, and aggregate normalization do not imply this
missing bridge.

Both production sources pass strict trust-zero and warnings-as-errors,
their respective 8,904-job and 9,004-job target builds, import-only API and
permitted-axiom probes, private-leak and import-necessity audits, and source
hygiene.  These are source gates only; no final integrated metric is
recorded.  The locked pages retain the order equation (5.38), integrated
`L1` with Proposition 4.5(4), equation (1.11), then equation (5.39), while
Remark 5.13 forbids assuming class-constancy.  Proposition 5.12 remains
open.

### Exact 10-path staged-index final molecular closure

The exact staged index consists of `Boltzmann.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorFiniteBranchUpperClassFirst.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorSelectedRawBranchMeasurability.lean`,
`blueprint/lean_decls`, `docs/ASSUMPTIONS.md`, `docs/FABLE5_HANDOFF.md`,
`docs/MOLECULE_SCOPE.md`, `docs/PAPER_TO_LEAN.md`, `docs/PROGRESS.md`, and
`scripts/AxiomAudit.lean`.  `scripts/verify.sh` passes all ten gates on these
paths with exit code 0.  The final molecular counts are 9,225 build jobs, 569
umbrella modules, 570 trust-audited files, a
569-module/1,083-internal-edge import DAG, 4,096 audited declarations using
only `Classical.choice`, `Quot.sound`, and `propext`, and 6,249 blueprint
declarations.  English passes on 15 files; documentation links pass on 15
files and 10 local links.  Gate 9 records the expected `Examples`-absent
skip, and gate 10 is clean.  These metrics supersede the preceding source-
only qualification.

The selected-raw molecular source remains frozen at 407 lines/20,198 bytes,
one necessary import, eight public declarations and no private declarations,
SHA-256
`28a41540150212ecaedcd9db14dceafc7a7b9fe2b6247996e9c7037bd3782fff`.
The fixed-tail upper molecular source remains frozen at 1,443 lines/71,793
bytes, one necessary import, four public theorems, ten private declarations
and no structure, SHA-256
`f4a28c6f68418f02471413cc1687be13936e62084c33508cde2f5cb0ef150c72`.

The molecular frontier is unchanged by registration.  The selected raw
branch requires measurable inverse branches and the two literal molecular
multipliers, while general density and the majorant branch remain external.
Strict pair covariance still lacks the created-class relabeling, equation-
(5.26) commuting square, and raw flow/indicator/`A_L(F)` covariance; the
arbitrary root-fixed tail permutation has no proved within-component order
property required by Definition 5.7(2c).  The upper construction removes
`zeroBoundary` only from fixed-`k` endpoints and supplies no cross-`k`
`majorant_nonroot_l1`, zero extension, or off-support majorant identity.
Proposition 5.12 remains open.

### Cross-tail molecular carrier and normalization-orbit scope

`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`
is authoritative at 538 lines/26,247 bytes, SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`,
with one import, four public theorems, one private theorem, and one private
`SigmaFinite` instance.  It passes strict trust-zero warnings-as-errors,
its 9,005-job target build, and the permitted-axiom audit using only
`Classical.choice`, `Quot.sound`, and `propext`.  This source checkpoint does
not claim final integrated-project metrics.

The molecular route keeps the exact representative and its nonroot volume.
A generic nonnegative `HasSum` and integrable target yield the termwise
integrability and summed integrals of norms required by
`Definition538IntegralTsumBoundary`.  The next layers preserve the physical
sector molecule, identify the realized paper-root zero extension with that
sector majorant, prove the zero-extended cross-tail result, and reconstruct
the complete `zeroBoundary`.  The last step still requires joint
`AEStronglyMeasurable` for every molecule `M`, physical `support`, root
configuration, and `k`.  The currently available identity-canonical anchors
do not transport this property across all representatives.

The ignored selected carrier composition
`tmp/SelectedRawUpperClassFirstScratch.lean` is frozen at 557 lines/27,240
bytes, SHA-256
`c65a7ad122e2e2211268fda97b0567e326ab17a094fabea3289d0b2ec5f5f08f`,
and passes strict compilation.  It remains nonproduction because the finite
inverse carrier, truncated indicator, reconstructed `A_L(F)`, general
density, and majorant branch are still premises.

The ignored order-carrier audit
`tmp/NormalizationOrderPreservingBridgeScratch.lean` is frozen at 586
lines/28,222 bytes, SHA-256
`ad8101d12062b778605f062c2568d987b670bfe837b451aea47a7357f1d4b0db`,
and passes strict compilation with only the permitted axiom trio.
Definition 5.7(2c), locked on page 41, asks for order preservation within
each component, not merely equal cardinality or fixed root labels.  The
equation-(5.37) identity-orbit normalization on pages 48--49 uses an
arbitrary root-fixed isomorphism, so that molecular condition is absent.
The scratch instead reaches a source-dependent point of the complete
Remark-5.13 orbit and proves the order condition there.  Remark 5.13 on page
48 forbids silently flattening that orbit point to identity.  The page-44
created-class bridge, equation-(5.26) naturality, and raw flow,
indicator, and `A_L(F)` covariance remain missing, hence the result is not
promoted.

The locked downstream sequence remains equation (5.38), Proposition 4.5(4)
on integrated `L1`, equation (1.11), and equation (5.39).  Proposition 5.12
remains open.

### Exact nine-path cross-tail integrated molecular closure

The exact staged index consists of `Boltzmann.lean`,
`Boltzmann/HardSphere/Proposition512Equation538PhysicalActualErrorCrossTailMajorantL1.lean`,
`blueprint/lean_decls`, `docs/ASSUMPTIONS.md`, `docs/FABLE5_HANDOFF.md`,
`docs/MOLECULE_SCOPE.md`, `docs/PAPER_TO_LEAN.md`, `docs/PROGRESS.md`, and
`scripts/AxiomAudit.lean`.  `scripts/verify.sh` passes all ten gates on
exactly this nine-path index with exit code zero.  The integrated molecular
counts are 9,226 build jobs, 570 umbrella modules, 571 trust-audited files,
a 570-module/1,084-internal-edge import DAG, 4,100 declarations audited with
only `Classical.choice`, `Quot.sound`, and `propext`, and 6,253 blueprint
declarations.  English passes on 15 files; documentation links pass on 15
files and 10 local links.  Gate 9 records the expected skip for the absent
`Examples` tree, and gate 10 is clean.  This closure supersedes every
pending or source-only molecular metric above.

The authoritative cross-tail molecular source remains unchanged at SHA-256
`426107f0d9c2abfcf3aa463f2148fc956ed196ffc34f22b6ecc3961b114f5f62`.
No carrier premise is erased by integration: joint measurability remains
quantified over all `M`, `support`, `root`, and `k`; identity anchors alone
cannot transport it; selected-raw and covariance carriers remain missing;
and both ignored scratches remain outside production.  The established
scope and locked paper order are unchanged.  Proposition 5.12 remains open.

### Empty cumulant in the Proposition-3.25 specification

The Proposition-3.25 package now carries
`Boltzmann.Molecule.Proposition325EmptyCumulant`.  This is the explicit
`E_empty = 1` convention in the hypothesis of Proposition 5.16 on printed
page 49, restricted to the same discrete layer times used by equation (3.15).
It makes the empty-subset term of the cumulant expansion identifiable with
the complete one-particle tensor product.  It does not change any molecule
quotient, construct a cumulant, or extend the convention to arbitrary time.

### Proposition-3.25 paper-label transport at the empty subset

The one-based carrier remains the authoritative representation in
`CumulantFormula.lean`.  The new public bridge does not replace it by `Fin s`;
it proves the equivalence needed by consumers.  Inverse-coordinate evaluation
is pointwise exact, the `H = empty` tensor is the complete product over the
corresponding `Fin s` coordinates, and product phase volume is unchanged.
Both the arbitrary-function-minus-tensor and tensor-minus-tensor extended
`L¹` quantities are transported by literal equality.

The original-flow correlation is treated the same way.  Pulling
`proposition325ExactCorrelation` back along the inverse coordinate equivalence
gives the existing equation-(1.11) `rescaledCorrelation`; a
`MatchesOriginalFlow` witness transports both its real-valued equality and its
`ne_top` premise.  No molecule quotient, root-label filter, flow realization,
or cumulant formula is changed.  The page-62 tensor estimate consumes this
bridge only for positive `s`, while the representation lemmas correctly retain
the empty-carrier case.
