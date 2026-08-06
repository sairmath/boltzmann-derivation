# Hard-sphere trajectory scope

Status: source semantics frozen for the first trajectory implementation.

This note fixes the trajectory, collision, modified-dynamics, and exceptional-set
interface that the Lean development must preserve. It is based on
arXiv:2408.07818v3, using the printed page numbers in the source file
`../paper/2408.07818v3.pdf` relative to the independent project root. Section 1
records literal paper content. Section 2 records edge cases that follow from,
or remain ambiguous in, that content. Section 3 records project representation
choices. A project choice is not a replacement for a paper statement.

## 1. Frozen paper content

### 1.1 Original hard-sphere dynamics

**Source:** Definition 1.1, printed pages 3-4, equations (1.1)-(1.5), and
Figure 1 on printed page 4.

The surrounding context fixes a dimension `d >= 2`, a particle number `N`,
and a hard-sphere diameter `epsilon`. A particle state is

```text
z_j = (x_j, v_j),
```

and a configuration is `z_N = (z_j)_(1 <= j <= N)`. The non-overlap domain is

```text
D_N := {z_N in R^(2 d N) : |x_i - x_j| >= epsilon for every i != j}.  (1.1)
```

For initial data `z_N^0 in D_N`, Definition 1.1(3) specifies the trajectory in
the following causal order.

1. `z_N(0) = z_N^0`.
2. Suppose the trajectory is known for every `t' in [0,t]`. If
   `|x_i(t) - x_j(t)| = epsilon`, set

   ```text
   omega := (x_i(t) - x_j(t)) / epsilon in S^(d-1)

   x_i(t+) = x_i(t),
   x_j(t+) = x_j(t),
   v_i(t+) = v_i(t) - ((v_i(t) - v_j(t)) dot omega) omega,
   v_j(t+) = v_j(t) + ((v_i(t) - v_j(t)) dot omega) omega.       (1.2)
   ```

3. If particle `i` has no partner `j` for which the scenario in step 2 occurs,
   then

   ```text
   d/dt (x_i, v_i) = (v_i, 0).                                  (1.3)
   ```

Here `t+` means the right limit at `t`. Positions are always continuous.
Velocities are always left-continuous, so the displayed value at the event is
the incoming value:

```text
v_j(t) = v_j(t-).
```

Figure 1 explicitly calls `(v_i(t),v_j(t))` incoming and
`(v_i(t+),v_j(t+))` outgoing. Thus a state evaluator at an event time must
return the incoming state; the outgoing state governs times immediately after
the event.

The flow and its operator are

```text
H_N(t) : D_N -> D_N,       H_N(t)(z_N^0) = z_N(t),               (1.4)
(S_N(t)f)(z_N) = f((H_N(t))^(-1) z_N).                           (1.5)
```

Definition 1.1(5) calls an occurrence of (1.2) a collision and says that these
collisions correspond exactly to discontinuities of the velocities.

The trigger in Definition 1.1(3b) is printed only as the contact equality
`|x_i(t)-x_j(t)| = epsilon`; it does not print an incoming-sign hypothesis.
The explicit pre-collisional sign first appears in Definition 3.7. The Lean
statement of Definition 1.1 must not silently insert that later hypothesis or
replace the printed trigger with a strict inequality.

### 1.2 Regular original trajectories and their exceptional set

**Source:** Proposition 1.2, printed page 4; the convention immediately after
the proposition on printed page 5; source reference [1].

Within the fixed `d`, `N`, and `epsilon`, the proposition has this quantifier
order:

```text
there exists a closed Z subset D_N, with Lebesgue measure zero,
such that the time evolution exists and is unique on D_N \ Z,
and the following three properties hold on that same regular domain.
```

The properties are:

1. no two collisions happen at the same time;
2. the total number of collisions has an absolute upper bound depending only
   on `d` and `N`;
3. for every `t >= 0`, `H_N(t)` is a measure-preserving diffeomorphism from
   `D_N \ Z` to itself, and for every `t,s >= 0`,

   ```text
   H_N(t+s) = H_N(t) H_N(s).
   ```

This is one global closed null set in the printed proposition, not a new
exceptional set chosen separately for each time. The collision bound is
uniform in the initial state, elapsed time, and `epsilon`.

On printed page 5 the paper says that it will ignore `Z` and will no longer
distinguish `D_N` from `D_N \ Z`. It says that the same convention will be
used for the modified dynamics introduced later. That is a prose convention,
not a definitional equality that Lean may adopt.

### 1.3 Admissible trajectories, collisions, and overlaps

**Source:** Definition 3.7 and Figure 4, printed page 27.

Definition 3.7 begins with an arbitrary particle trajectory
`z(t) = z_N(t) = (z_j(t))_j`, explicitly with no a priori equation or
restriction. It is admissible precisely when all of the following hold.

1. Each `z_j(t) = (x_j(t),v_j(t))` is piecewise linear; `x_j` is continuous;
   `v_j` is left-continuous; and the discrete set of velocity-discontinuity
   times is called the set of collisions.
2. At every collision time `t`, there are exactly two particles, and only
   those two particles, whose velocities are discontinuous. For those
   particles there is `omega in S^(d-1)` such that

   ```text
   x_i(t) - x_j(t) = epsilon omega,
   (v_i(t) - v_j(t)) dot omega <= 0,
   ```

   and their positions and velocities obey the update (1.2). Definition 3.7
   calls this entire collection of requirements the pre-collisional
   condition.
3. An overlap is a time `t` at which, for two particles `i,j`, there is
   `omega in S^(d-1)` with

   ```text
   x_i(t) - x_j(t) = epsilon omega,
   (v_i(t) - v_j(t)) dot omega <= 0,
   ```

   but `v_i` and `v_j` are continuous at `t`.

The inequality is non-strict in both clauses. A collision is defined first by
a velocity discontinuity, whereas an overlap requires continuity. These event
notions must therefore remain separate predicates.

Figure 4 explicitly permits `|x_i-x_j| < epsilon`. Two particles that reach
distance `epsilon` from inside do not collide and do not change velocity,
because they fail the pre-collisional sign condition. Consequently,
admissibility is not a non-overlap invariant and is strictly more general than
ordinary hard-sphere motion on `D_N`.

The word "discrete" in Definition 3.7 is not the finite-collision conclusion
of Proposition 1.2 or Proposition 4.5. Finiteness on bounded time intervals is
obtained only after excluding the relevant exceptional initial data.

### 1.4 Topological reduction and its time intervals

**Sources:** Definitions 3.5-3.8 and Remark 3.9, printed pages 27-28.

Definition 3.5(1) writes `S_n` for the descendants of an atom `n`, including
`n` itself by convention. Definition 3.5(2) defines the strict order
`n' prec n` to mean that `n' != n` and `n'` is a descendant of `n`. These
conventions are used in Definition 3.17.

Definition 3.6(2) distinguishes the following cardinalities:

```text
|M|       number of atoms,
|M|_O     number of O-atoms,
|M|_p     number of particle lines,
|M|_r     number of root particle lines,
|M|_(p\r) number of non-root particle lines.
```

For an admissible trajectory on the closed interval `[0, ell*tau]` and a
molecule with `ell` layers, Definition 3.8 says that a topological reduction
is a bijection between maximal ov-segments of the molecule and maximal linear
pieces of the trajectory, subject to all four requirements below.

1. Intersection at a C-atom corresponds to a collision; intersection at an
   O-atom corresponds to an overlap.
2. The atom-to-event correspondence preserves order. It is bijective on
   collisions. It is injective, but need not be surjective, on overlaps.
3. Ov-segments on the same particle line correspond to pieces belonging to
   the same physical particle trajectory.
4. An event corresponding to an atom in layer `r` occurs in the closed
   interval

   ```text
   [(r-1)*tau, r*tau].
   ```

Remark 3.9 says that a trajectory's topological reduction need not be unique:
O-atoms may represent an arbitrary subset of the actual overlaps. It also says
that there is always a unique topological reduction that is a C-molecule.

The layer intervals are literally closed. Adjacent layers therefore share a
boundary time. The definition does not provide a tie-breaking rule that
assigns an event at `r*tau` to only one of the adjacent layers.

### 1.5 Modified dynamics and causal quantifier order

**Source:** Definition 3.15, printed pages 29-30, equations (3.3)-(3.4).

The governing property `Pro` is fixed first. Given an admissible trajectory
`gamma` and two particles `p,p'`, its truth value
`Pro(gamma,p,p')` is required to be uniquely determined.

After fixing `Pro`, Definition 3.15 fixes initial data `z^0` and defines
`z^Pro(t,z^0)` recursively in time:

1. `z^Pro(0) = z^0`.
2. Suppose `z^Pro(t')` is known for every `t' in [0,t]`, and let `gamma` be
   that restricted admissible trajectory. If two particles satisfy the
   Definition 3.7(2) pre-collisional condition at `t` and
   `Pro(gamma,p,p') = True`, they collide according to (1.2).
3. If a particle has no partner satisfying step 2, it has no collision and
   moves linearly according to (1.3).

Thus the quantifier and dependency order is:

```text
fix Pro;
fix z^0;
for each candidate time t, use only the already known prefix [0,t];
for each candidate pair, evaluate Pro on that prefix and pair;
then perform the collision or free-flight branch.
```

The flow map is printed as a total map on the full configuration space,

```text
H^Pro(t) : R^(2 d N) -> R^(2 d N),
H^Pro(t)(z^0) = z^Pro(t).                                       (3.3)
```

It need not be injective. The paper therefore defines

```text
(S^Pro(t)f)(z)
  = sum over z^0 satisfying H^Pro(t)(z^0)=z of f(z^0).           (3.4)
```

Collisions and overlaps for modified dynamics are those of Definition 3.7.
Definition 3.15 uses labels `[N] = {1,...,N}` but explicitly permits a general
label set `lambda`, replacing the subscript `N` by `lambda`.

Definition 3.15 gives no resolution rule if more than one qualifying pair is
available at the same time. It also gives no general measurability,
non-accumulation, or well-posedness hypothesis on an arbitrary
history-dependent `Pro`.

### 1.6 The well-definedness claim for modified dynamics

**Source:** Remark 3.16, printed page 30.

Remark 3.16 says that, up to Lebesgue-null sets, modified dynamics are
well-defined just as in Definition 1.1 and produce admissible trajectories. It
again permits `|x_i-x_j| < epsilon`, does not restrict the initial state to
`D_N`, and permits collisions only under the pre-collisional condition. Its
summary slogan is

```text
collision iff pre-collisional and Pro holds.
```

It says that the dynamics are completely determined by `Pro`, and lists the
molecule-prescribed, extended, and truncated dynamics as examples.

This is the paper's literal broad claim. The only detailed exceptional-set
argument later in the paper is for the concrete E- and T-dynamics in
Proposition 4.5 and Appendix A. The project must not turn Remark 3.16 into an
unconditional Lean theorem for every function of a trajectory history.

### 1.7 Molecule-prescribed dynamics

**Source:** Definition 3.17 and footnote 6, printed page 30; Definitions 3.5
and 3.8 and Remark 3.9 as cited there.

Fix a C-molecule `M`. For the particle set `p(M)`, Definition 3.17 sets
`Pro(gamma,p,p') = True` exactly when all of the following hold:

```text
M' subseteq M,
p and p' intersect at a C-atom n in M \ M',
S_n \ {n} subseteq M'.
```

Here `M'` is the unique C-molecule that is the topological reduction of the
history `gamma`; its uniqueness is the assertion of Remark 3.9. The convention
that `S_n` contains `n` comes from Definition 3.5.

If the prescribed molecule contains O-atoms, the paper first deletes all
O-atoms and uses the resulting C-molecule to prescribe the dynamics.

Footnote 6 modifies the layer-time requirement for a prefix. If
`t in [ell*tau,(ell+1)*tau]`, the prefix reduction `M'` has `ell` layers. An
event for a layer `ell' < ell` must occur in
`[(ell'-1)*tau,ell'*tau]`, while an event in the current top layer
`ell' = ell` must occur in `[(ell-1)*tau,t]`. All these intervals are printed
as closed intervals.

### 1.8 Extended and truncated dynamics

**Sources:** Definitions 3.11-3.13, printed page 29; Definitions 4.1 and 4.3,
Remarks 4.2 and 4.4, and Proposition 4.5, printed page 35.

Definition 3.11 obtains clusters by deleting all O-atoms and taking the
connected components of the remaining C-molecule. Definition 3.12 calls a
molecule containing only C-atoms a C-molecule. Definition 3.13 defines

```text
rho(A) = number_of_bonds(A) - |A| + number_of_components(A)
```

and calls this the recollision number.

Definition 4.1 defines E-dynamics by the constant rule

```text
Pro(gamma,p,p') = True.
```

Remark 4.2 says every pre-collisional configuration collides in E-dynamics.
Once the distance of a pair becomes at least `epsilon`, it stays at least
`epsilon`. E-dynamics extends O-dynamics from `D_N` to all of `R^(2 d N)` and,
on initial data in `D_N`, agrees with O-dynamics as stated in Proposition 4.5.

Definition 4.3 fixes `(Lambda,Gamma)` and defines T-dynamics by equation (4.2).
Let `M` be the unique C-molecule topological reduction of the prefix, and let
`M_i,M_j` be the connected components containing `p,p'`. Then

```text
Pro(gamma,p,p') = True iff either

  M_i = M_j and rho(M_i) <= Gamma - 1,

or

  M_i != M_j and |M_i| + |M_j| <= Lambda
               and rho(M_i) + rho(M_j) <= Gamma.                (4.2)
```

Equation (4.2) literally uses `|M_i|` and `|M_j|`, which Definition 3.6(2)
defines as numbers of atoms. It does not print the particle-line subscript
`p` in this equation. By contrast, Proposition 4.5(5) literally concludes
`|M_j|_p <= Lambda` for each connected component. The formalization must
preserve both printed statements and prove the bridge needed in the paper; it
must not silently edit (4.2) into a particle-line inequality.

Proposition 4.5 asserts all of the following.

1. E- and T-dynamics are well-defined and admissible outside a
   Lebesgue-null set of initial configurations.
2. On initial data in `D_N`, E-dynamics agrees with O-dynamics, including the
   flow maps; the transport operators agree when `f` is supported in `D_N`.
3. For all `t,s >= 0`, E-dynamics satisfies the flow and operator semigroup
   laws (4.3). In general T-dynamics need not satisfy a flow law.
4. The E- and T-transport operators preserve the `L^1` integral, equation
   (4.4).
5. Every T-cluster satisfies `|M_j|_p <= Lambda` and
   `rho(M_j) <= Gamma`. For O-, E-, and T-dynamics, the number of collisions
   has an absolute upper bound depending only on `d` and `N`.

### 1.9 Modified exceptional sets

**Source:** proof of Proposition 4.5 in Appendix A, printed pages 186-188;
the exceptional-set statement and equations (A.1)-(A.2) are on printed page
187.

For each of the concrete E- and T-dynamics, Appendix A states that the initial
configurations with any of the following behavior form a Lebesgue-null set:

1. two collisions happen at the same time;
2. infinitely many collisions happen in a finite time interval;
3. a collision happens at a prescribed fixed time.

The proof of this exceptional-set assertion is only the sentence that it
follows from the same proof as reference [1]. The first two clauses exclude
simultaneous collisions and finite-time collision accumulation on a global
regular set. The third clause is quantified after choosing the fixed time; it
must not be strengthened into one null set on whose complement no collision
ever occurs.

Appendix A proves the E semigroup property from the fact that future E-motion
depends only on the current configuration, not on prior collision history. It
argues that E- and O-dynamics agree because, once a pair's distance is at least
`epsilon`, it remains so. In that proof the paper says the initial pairwise
distances are `> epsilon`, although `D_N` in (1.1) is defined using
`>= epsilon`. This strict/non-strict mismatch must be recorded rather than
silently resolved.

For integral preservation, Appendix A partitions configuration space into a
countable family of open collision strata with fixed colliding pairs and fixed
time order. On each stratum the restricted flow is injective and volume
preserving; equations (A.1)-(A.2) then establish (4.4). This is the justification
for the fiber sum in (3.4) for the concrete flows, not a general theorem that
an arbitrary fiber sum is measurable or integrable.

The paper's use of reference [1] and the collision-count sources is tracked in
`docs/ASSUMPTIONS.md`; those results remain explicit external inputs until
formalized.

## 2. Edge conditions that the formalization must preserve

### 2.1 One-sided values and endpoints

- At a collision time, `z(t)` contains the incoming velocity and `z(t+)`
  contains the outgoing velocity. A right-continuous path convention would
  reverse the paper's convention and is not acceptable at the public
  interface.
- Left continuity at the lower endpoint `t=0` must be interpreted relative to
  the trajectory domain. The paper fixes `z(0)=z^0` but does not separately
  define a state at `0-` or a special collision policy for initially touching
  particles.
- A trajectory restricted to `[0,T]` can have an event at `T`, while its
  outgoing value is a right limit beyond the restricted interval. A finite
  horizon representation must therefore either be a restriction of a
  longer trajectory or store the event's outgoing state explicitly.
- Definition 3.8 and footnote 6 use closed layer intervals. No canonical
  half-open reassignment belongs in the paper-facing definition.
- Appendix A gives nullity of a collision at a fixed time for E/T dynamics.
  It does not state the analogous nullity for overlaps. Therefore fixed-time
  collision nullity alone cannot justify a unique half-open layer assignment
  for O-atoms.

### 2.2 Grazing contact

The pre-collisional inequality is `<= 0`. At equality, the update (1.2) is the
identity on both velocities. Definition 3.7 nevertheless defines a collision
through a velocity discontinuity, so an equality case cannot be a collision
under that event definition and satisfies the continuity part of the overlap
definition. Remark 3.16's "collision iff" slogan does not spell out this
degenerate case.

Lean must retain `<= 0` in `PrecollisionalAt`, retain discontinuity in
`CollisionAt`, and retain continuity in `OverlapAt`. It may prove that a
genuine collision has strict negative normal relative velocity, but it may not
change the source definition to `< 0`. A rule authorizing a contact and the
actual occurrence of a nontrivial collision should be distinct notions.

### 2.3 Simultaneous events

The paper supplies no multi-collision update and no tie-breaking order.
Proposition 1.2 excludes simultaneous collisions for regular O-trajectories;
Proposition 4.5 and Appendix A exclude them almost everywhere for E- and
T-trajectories. Therefore the regular Lean execution model must require at
most one collision pair at each time. It must not invent sequentialized binary
updates for singular simultaneous configurations.

An overlap of one pair can, from Definition 3.7 alone, occur at the same time
as a collision of another pair. The cited exceptional-set statements exclude
two simultaneous collisions, not all collision-overlap or overlap-overlap
coincidences. Any stronger genericity property needs its own proof or explicit
input.

For an arbitrary `Pro`, multiple qualifying pairs or finite-time accumulation
remain genuine well-posedness obligations. They are not resolved by the
syntax of Definition 3.15.

### 2.4 Domain boundaries and totality

- O-dynamics starts in the closed domain `D_N`, including initial contacts.
  The paper does not separately state how singular initial contacts are
  classified before the exceptional set is removed.
- Modified dynamics start in all of `R^(2 d N)` and may contain particles at
  distance less than `epsilon`.
- The paper writes total flow maps while simultaneously suppressing null
  exceptional sets. Lean must expose the regular domain or an explicit
  totalization and prove that any result is independent of the totalization
  almost everywhere.
- A function on configurations is not enough to recover T-dynamics as a
  semigroup, because the rule depends on collision history. This is why the
  paper proves a semigroup law for E but explicitly declines one for T.

## 3. Conservative Lean representation proposal

Everything in this section is a project choice. The definitions in Section 1
remain the source specification against which these choices are checked.

### 3.1 Separate raw paths, event witnesses, and regular executions

Use a label type `Iota` with decidable equality and finiteness assumptions
where needed. Keep position and velocity in a finite-dimensional Euclidean
space. A schematic split is:

```text
PhasePoint d          := Position d x Velocity d
Configuration Iota d := Iota -> PhasePoint d
RawTrajectory Iota d := R_nonneg -> Configuration Iota d
```

Do not make `RawTrajectory` itself encode non-overlap, dynamics, or
right-continuity. Put the paper conditions into predicates or structures:

```text
AdmissibleOn epsilon T trajectory
OriginalExecution epsilon initial trajectory
ModifiedExecution epsilon rule initial trajectory
RegularExecution ...
```

`AdmissibleOn` should express Definition 3.7 literally, including piecewise
linearity, position continuity, velocity left continuity, and a discrete set
of discontinuities. `OriginalExecution` and `ModifiedExecution` add the
appropriate free-flight and collision-law clauses. `RegularExecution` adds
the exceptional-set consequences such as unique collision pair per time and
finite collision lists on bounded horizons.

This separation avoids incorrectly deriving finite event data from bare
admissibility.

### 3.2 Event records

For proofs on a fixed regular horizon, use a finite time-ordered collision
event list derived from `RegularExecution`. A collision event should store:

- its time in `[0,T]`;
- an unordered pair of distinct labels;
- the contact normal `omega` and its unit-length proof;
- the contact equation and non-strict pre-collisional sign;
- the (1.2) outgoing update;
- proofs that exactly those two velocities are discontinuous;
- enough data to evaluate the outgoing state even when the event is at `T`.

Do not define collision solely as membership in this list. First define the
path-level predicate `CollisionAt`; then prove the regular event list enumerates
it exactly.

An overlap should remain a path-level witness containing a time, pair,
contact normal, contact/sign proofs, and continuity proofs. It need not be
globally enumerated. A topological-reduction certificate may carry the finite
selected overlap witnesses represented by its O-atoms, because Remark 3.9
allows an arbitrary subset of actual overlaps.

### 3.3 Primitive path predicates

Keep the following notions distinct:

```text
PrecollisionalAt epsilon trajectory t i j omega
CollisionAt      epsilon trajectory t i j
OverlapAt        epsilon trajectory t i j
AuthorizedAt     epsilon rule prefix t i j
```

`PrecollisionalAt` uses contact and `normalRelativeVelocity <= 0` exactly.
`CollisionAt` additionally requires the velocity discontinuity, exactly two
discontinuous particles, and update (1.2). `OverlapAt` uses contact, the same
non-strict sign, and continuity of the two velocities. `AuthorizedAt` combines
the pre-collisional witness with the governing rule but does not by itself
assert a nontrivial velocity jump.

Define explicit incoming and outgoing accessors. At an event,

```text
incoming(event) = trajectory(event.time),
outgoing(event) = rightLimit trajectory event.time.
```

This makes the left-continuous convention visible in theorem statements.

### 3.4 Governing rules and prefixes

A governing rule should consume a genuine restricted-history object, not an
unrestricted function that can inspect future states. Schematically:

```text
GoverningRule :=
  for every t, TrajectoryPrefix t -> UnorderedPair Iota -> Bool
```

The prefix includes the endpoint `t`, matching `[0,t]` in Definition 3.15.
If the implementation uses a predicate rather than `Bool`, include a
decidability/unique-determination field to preserve Definition 3.15(1).

Do not offer a total `flowOfRule` for every `GoverningRule`. Introduce a
`WellPosedRule` or execution witness carrying existence, uniqueness,
measurability, no simultaneous authorized collisions, and no finite-time
accumulation as required by the theorem being proved. Provide concrete
constructions for molecule-prescribed rules, and use the explicit modified
regularity input for E/T until Appendix A's appeal to [1] is formalized.

The T state used to evaluate the rule includes the unique C-molecule reduction
of the prefix. This historical state must not be discarded when restarting a
trajectory, which prevents an unjustified T semigroup theorem.

### 3.5 Layer endpoints and topological-reduction certificates

The paper-facing certificate should use closed membership
`eventTime in [(r-1)*tau,r*tau]`. It should not compute a unique layer from an
event time.

An internal half-open convention may be introduced only as a derived adapter:

- for collisions, after assuming or proving that no collision occurs at any
  relevant layer boundary;
- for overlaps, only with an additional no-boundary-overlap hypothesis or an
  explicit layer assignment carried by the O-atom certificate.

The second approach is the conservative default for overlaps. It preserves
Remark 3.9's non-uniqueness rather than manufacturing a canonical O-reduction.

### 3.6 Exceptional sets and flow maps

Represent the regular domains explicitly. For O-dynamics, the interface for
Proposition 1.2 should provide the single closed null set `Z`, invariant flow
on `D_N \ Z`, uniqueness, absence of simultaneous collisions, the uniform
collision bound, measure preservation, diffeomorphism, and the pointwise
semigroup law on that domain. If an early proof needs only a measurable
measure-preserving equivalence, derive it from the full interface; do not label
the weaker projection as the formalization of Proposition 1.2(3).

For E/T, keep separate:

- the global null set excluding simultaneous collisions and finite-time
  accumulation;
- the null set depending on a prescribed fixed time and excluding a collision
  at exactly that time.

Any total map on all configurations should be an explicit arbitrary extension
from the regular domain. Public measure statements should be phrased almost
everywhere or proved independent of that extension. Do not identify a conull
subtype with the ambient space definitionally.

### 3.7 Transport operators

For O-dynamics, construct the operator from the regular measure-preserving
equivalence, retaining equation (1.5) on the regular domain.

For a non-injective modified flow, equation (3.4) requires controlled fibers
and measurability. The initial implementation should either:

1. prove finite or countable fibers on the collision strata used in Appendix
   A and define the sum with those proofs; or
2. represent transport first as a pushforward/kernel and prove that its
   density equals the paper's fiber sum for E/T.

It must not form an unqualified sum over an arbitrary set-valued fiber of an
arbitrary history rule. Semigroup declarations are allowed for O and E only
at this stage; T and general modified dynamics carry no such field.

## 4. Initial proof obligations and non-goals

The first trajectory layer should establish, in this order:

1. algebra of the binary update (1.2), including position preservation,
   momentum and kinetic-energy preservation, involutivity, and the change of
   normal relative velocity;
2. the one-sided event evaluator and the separation of pre-collision,
   collision, and overlap predicates;
3. admissible-path and regular finite-event representations, with conversion
   from the regular representation to the literal Definition 3.7 predicate;
4. O-, molecule-prescribed, E-, and T-rule specifications with the exact
   causal dependency order;
5. explicit regular-domain flow interfaces and exceptional-set dependencies;
6. topological-reduction certificates with closed endpoint conditions;
7. operator constructions only after fiber and measurability obligations are
   available.

The following are non-goals for this layer:

- resolving a simultaneous multi-particle collision by an invented order;
- replacing `<= 0` by `< 0` in the source-facing pre-collisional predicate;
- identifying contact, authorized contact, collision, and overlap;
- claiming well-posedness for every history-dependent governing rule;
- declaring T-dynamics to be a semigroup;
- replacing closed layer intervals by half-open intervals in Definition 3.8;
- treating `D_N` and its conull regular subset as the same Lean type;
- correcting the atom-count notation in (4.2) without a source-level reason.

Any later change to one of these frozen choices requires a source citation and
an update to this document before the corresponding public Lean declaration is
changed.
