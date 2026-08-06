# Molecule finite-combinatorics scope

Status: source semantics frozen; implementation step 1 (finite incidence
identities and edge forms) is complete.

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
- Figure 8 and Definition 3.18, equations (3.5)-(3.6), printed page 31;
- Definition 3.19, printed page 31, and Figure 9, printed page 32;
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

Delete every O-atom as in Definition 3.10, leaving only C-atoms. The connected
components `(M_1,...,M_k)` of the resulting molecule are the clusters of the
original molecule. Definition 3.12 calls a molecule with only C-atoms a
C-molecule and states that clusters are C-molecules.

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
from Definition 3.1(5c). For an empty line it does not. Requiring the inequality
for every line is the conservative elaboration of the word "lifespan", and its
status as an elaboration should remain documented.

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

The base definition calls `L` a collection of pairs but does not specify
ordered versus unordered pairs, distinct endpoints, absence of duplicate
links, or a matching condition. The drawing and physical meaning are
symmetric. A first Lean model should retain link identities with two endpoint
maps, or use unordered pairs only after the required no-loop/no-duplicate
properties are proved for the paper classes. It must not assume every line is
in at most one initial link.

### 2.6 Underspecified boundary cases in O-operations

Definition 3.10 explicitly handles a missing external atom when an incident
edge is a free end. It does not explicitly describe:

- a serial pair for which both external atoms are absent;
- a fixed end incident to the O-atom;
- the layer assigned to a newly created O-atom;
- whether the two selected edges for creation may coincide;
- whether creation is allowed when it would violate parent acyclicity.

The statement that particle lines and ov-segments are not broken determines
the intended strand reconnection, but it does not settle every boundary case
above. Lean should make creation a partial operation with explicit inputs and
well-formedness proofs. For deletion, cases not justified by the paper should
be hypotheses or separately reviewed extensions, not arbitrary behavior
hidden inside a total function.

The natural extension of a serial pair with no external atom is an empty free
end, but that is an implementation completion inferred from the line
invariants; it is not printed in Definition 3.10.

### 2.7 Empty components and clusters

Deleting O-atoms preserves empty particle lines. Definition 3.11 calls the
connected components of the remaining C-molecule clusters, but does not spell
out whether an empty-end-only component belongs to the enumerated cluster
list. Later passages sometimes separate possible empty ends from a connected
layer and, still later, explicitly say that empty ends are being allowed as
clusters for convenience. The base implementation should distinguish
atom-bearing C-components from empty-line components. Any theorem treating an
empty line as a cluster must state that convention explicitly.

### 2.8 Same-layer order

Layer monotonicity uses `>=`, so layer values alone do not determine event
order or descendants. The parent reachability relation remains necessary
inside each layer. Sorting atoms only by layer would lose source information.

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
linkEnds   : Link -> BottomEnd x BottomEnd
```

`Port` is a finite type of atomic edge incidences. It is necessary because two
different incidences may have the same atom and edge data in a multigraph-like
boundary case, and because valence counts incidences. Empty edges have no
ports. A nonempty end has one port. A bond has two ports. Distinct edges may
have identical atom endpoints.

The implemented incidence layer uses canonical finite identities wrapped by
a phantom `CarrierKind` tag. Thus atom, edge, port, line, and link identities
remain different Lean types even when two carrier counts happen to be equal.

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
9. start and finish values lie in the printed ranges, with
   `startLayer <= finishLayer`;
10. every atom on a line lies in that line's lifespan;
11. initial-link endpoints are bottom ends of lines starting at layer `1`, and
    initial links are absent unless `ell_lo = 1`;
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

### 3.7 Cluster representation

Construct the C-skeleton by certified O-suppression. Define clusters first as
the connected components containing C-atoms. Track empty-line components in a
separate finite set until a theorem explicitly adopts the later convenience
of calling them clusters.

Define the auxiliary cluster graph as an edge-identified multigraph:

```text
ClusterVertex := atom-bearing C-components
ClusterEdge   := O-atoms that reach a C-component on each of their two lines
```

The endpoint map records the two reached clusters. It may produce parallel
edges; do not quotient by endpoint pair. If an O-atom does not reach C-atoms
on both strands, keep that as a separately classified O-atom rather than
inventing a cluster endpoint.

The predicate that a cluster graph is a forest belongs to downstream molecule
classes such as Definition 3.20, not to `Molecule` itself.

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

### 3.10 Relationship to the current M0 spike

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

The finite-combinatorics track should proceed in this order:

1. finite incidence identities and edge forms;
2. the particle-line path certificate and end-line bijections;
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
