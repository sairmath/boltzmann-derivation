# Hard-sphere trajectory scope

> **Definition 3.17 author correction (2026-09-28).** The earlier printed-band
> and clipped-layer descriptions in this historical scope record are superseded:
> positive queries use the unique `n >= 1` with `(n-1)*tau < t <= n*tau`,
> candidate atoms inherit their original local layers exactly, and zero time
> remains a separate repository convention. Event windows themselves remain
> closed. The corrected source migration and verification status are recorded
> in [the current correction note](AUTHOR_317_LAYER_CORRECTION_PROGRESS.md);
> earlier validation receipts apply only to their original source versions.

Status: source semantics frozen; the original, modified, extended, and
conditional truncated-dynamics interfaces, Proposition 4.5 specification,
Definition-4.6/Proposition-4.7 domain interface, partial dynamics, and
Definition-5.3 interaction indicators are implemented.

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

### 1.9 Truncated and error domains and the E/T comparison

**Sources:** Definition 4.6, equations (4.5)-(4.6), and Proposition 4.7,
equation (4.7), printed pages 35-36.

For fixed `(Lambda,Gamma)`, equation (4.5) unions over `k in [1:N]` and over
unordered partitions `{lambda_1,...,lambda_k}` of the literal one-based label
set `[N]`, subject to `|lambda_j| <= Lambda`. For an initial configuration,
let `M_j` be the components of the unique C-molecule reduction of its
E-trajectory on the closed interval `[0,tau]`. Membership in
`D_N^(Lambda,Gamma)` requires exactly

```text
p(M_j) = lambda_j,
rho(M_j) <= Gamma
```

for every block/component. Thus the cardinality bound in (4.5) is the
particle-line bound `|M_j|_p <= Lambda`, not the unsubscripted atom count in
the visible equation (4.2). Equation (4.6) defines
`E_N^(Lambda,Gamma)` as the full ambient complement and prints the indicator
identity `1_E = 1 - 1_D`.

Proposition 4.7 states that for `z0 in D_N^(Lambda,Gamma)` and every
`t in [0,tau]`, the T- and E-flow maps agree. It then states equality of the
two transport operators for inputs supported in the truncated domain and,
for a general input, equation (4.7) after multiplication by its indicator.

The proof says that the terminal definition of the domain ensures the cluster
bounds throughout the whole E-history. That final-time-to-all-prefix
monotonicity is not a printed clause of Definition 4.6 and requires a theorem
about time-consistent semantic C-reductions. The formalization must isolate
that implication rather than silently build it into domain membership.

### 1.10 Modified exceptional sets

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

### 1.11 Partial dynamics and interaction indicators

**Sources:** Definition 5.1, equation (5.1), Remark 5.2, Definition 5.3,
Footnote 7, and Remark 5.4, printed pages 37-38.

For a literal subset `lambda subseteq [N]`, Definition 5.1 evolves only the
particles in `lambda` according to the same modified rule and freezes the
coordinates in its complement. The two displays in (5.1) sum over all
preimages of the partial flow, first for a function of `z_lambda` and then for
a function of the full configuration with `z_(lambda^c)` held fixed. When
`lambda=[s]`, the paper writes `z_s`, `H_s`, and `S_s`. For pairwise disjoint
subsets, the composed partial dynamics has the coordinatewise product flow
`product_j H_(lambda_j)(t)`.

Remark 5.2 warns that partial evolution is generally not the restriction of
the full evolution: cross-boundary collisions have been removed. In a
composition of disjoint partial dynamics, every pre-collision between two
different blocks is ignored.

Definition 5.3 fixes two one-layer C-molecules during the absolute interval
`[(ell-1)tau,ell*tau]` and introduces three indicator families.

1. `1_M^(Lambda,Gamma)` says that the truncated partial trajectory on `p(M)`
   reduces to `M`. Footnote 7 additionally excludes every pre-collisional
   configuration not represented by `M`.
2. `1_(M not~ M')` says that truncated partial dynamics on
   `p(M) union p(M')` has no cross-molecule collision.
3. `1_((M,e) not~ (M',e'))` uses the composition of the separate partial
   dynamics. It holds either when the two edge segments never become
   pre-collisional or when they become pre-collisional at some time `t_*` and
   the union-particle truncated governing predicate is false on the composed
   history through `t_*`.

Clause (3b) is existential. It does not say that `t_*` is the first such time
or that the set of such times has a minimum. The indicator is defined only
under the two molecule-reduction prerequisites. Remark 5.4 defines the
opposite interaction relation as the complement and uses it only as a more
restrictive upper bound than raw geometric overlap.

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

`HardSphere/ModifiedDynamics.lean` implements the Definition 3.15 interface
with a literal restricted function on `[0,t]`. An admissible history stores
only this prefix and the proposition that it has an admissible global
extension; the extension is not data available to the governing rule.
Prefix-equivalent admissible extensions are proved to give identical rule
inputs. The collision gate retains the printed non-strict pre-collisional
condition. The certificate stores the literal pointwise within-derivative
equation (1.3) whenever a particle has no enabled partner; the affine formula
on collision-free open intervals is proved from that field rather than stored
as a weaker replacement. A separate theorem shows that an actual Definition
3.7 collision is automatically strict, so an authorized purely grazing
identity update may prevent a certificate from existing; the module does not
promote Remark 3.16's broad almost-everywhere claim to a theorem for arbitrary
rules.

`Molecule/Governing.lean` implements Definition 3.17's combinatorial gate and
Footnote-6 time windows. Its `UniqueCMoleculePrefixReductionOracle` is named as
an unresolved low-level dependency rather than a constructed reduction.
`Molecule/GoverningSoundness.lean` now defines a strong certificate target for
connecting the selected relative view to the paper semantics. A global
admissible extension must exist; every extension must admit a matching
Footnote-6 C-reduction; and every matching candidate must classify to the same
view. An internal classification carries the Definition-8.1 realization,
complete line identities, translated atom layers, and physical-label
agreement. An `outsideAmbient` classification instead proves universally that
no such ambient submolecule realization exists, which makes the gate false.
The conditionally certified prescription predicates require this evidence
explicitly. No inhabitant is constructed. Moreover, the terminal collision
and overlap primitives still inspect an outgoing germ, so extension
independence is not yet established and this is not a completed history-local
semantics theorem.

`HardSphere/ExtendedDynamics.lean` implements Definition 4.1 by the literally
constant-true governing property. For every supplied modified-dynamics
certificate it proves collision if and only if the pre-collisional condition
and excludes overlap events. Total realization, almost-everywhere
well-definedness, separation preservation, and comparison with ordinary
dynamics remain the later Remark-4.2 and Proposition-4.5 obligations.

`HardSphere/TruncatedDynamics.lean` implements Definition 4.3 relative to an
explicit selected C-reduction of each history. The reduction oracle proves
existence and uniqueness only for its own relation; a separate semantic
soundness predicate requires a genuine positive- or zero-layer reduction
witness on some global extension for every accepted view.
`SemanticallyCertifiedDefinition43TruncationContext` packages this one-way
soundness evidence without asserting that such a context exists. It does not
prove completeness, extension independence, or Remark-3.9 uniqueness across
all admissible extensions.
The same-component threshold is represented over integers as
`rho <= Gamma-1`, so `Gamma=0` is not silently changed by natural-number
subtraction.

The visible equation (4.2) uses the atom-count notation `|M_i|`, whereas
Proposition 4.5(5) uses particle-line size. The module
therefore supplies separate atom-count and particle-line governing properties
and proves them equal only from an explicit gate-equivalence bridge. For each
supplied Definition-3.15 certificate, the selected rule is proved equivalent
to the complete two-branch collision gate. Total realization,
almost-everywhere well-definedness, both Remark-4.4 cluster invariants, and the
notation bridge remain named propositions or explicit inputs; no T semigroup
law is introduced.

`HardSphere/Proposition45.lean` records all five numbered parts of Proposition
4.5. `Proposition45SourceStatement` uses the particle-line T-rule required by
part (5), while requiring the exact atom-count/particle-line gate bridge so
that equation (4.2) is not silently edited. It also requires a semantically
certified reduction context in the limited one-way sense above; it does not
upgrade that context to extension independence. The package contains almost-everywhere E/T
well-definedness; E/O trajectory, flow, and supported-transport agreement on
the non-strict domain `D_N`; both E semigroup identities (4.3); both exact
real-integral identities (4.4); the T-cluster bounds; and one common collision
bound for O, E, and T.

The file does not prove the source statement from the dynamics definitions.
`Proposition45AlexanderRegularityInput` supplies one common null set for E/T
well-definedness and bounded-interval collision finiteness, while fixed-time
collision nullity retains the separate `forall t` quantifier from Appendix A.
Distinct simultaneous Definition-3.7 collision pairs are ruled out internally.
`Proposition45BFKTypeCollisionInput` exposes the ordinary BFK bound, the
subcollection E-bound, a T-bound, and domination by a common function.
Parts (2)-(4), the cluster invariant, total realizations, fiber summability,
and integrability remain independent exact inputs. In particular, equation
(4.4) is equality of integrals, not an unprinted norm identity, and the
Appendix-A strict/non-strict separation mismatch is not used to prove part
(2).

`HardSphere/TruncatedDomain.lean` implements Definition 4.6 with the literal
one-based label carrier and an unordered `Finpartition`. A
`Definition46ClusterPartitionWitness` bijects selected C-components with the
nonempty partition blocks and stores the exact particle-set equality and both
bounds. The cardinality of each physical particle-label set is proved equal
to the component particle-line count. The error domain is the exact ambient
complement, and the two indicator functions satisfy the printed identity. Its
context inherits only Definition 4.3's one-way reduction soundness, not
extension independence or a complete history-local reduction theorem.

`Proposition47SourceStatement` is the exact E/T trajectory-coincidence claim
on `[0,tau]`, not a constructed proof. Conditional on it, the supported-input
operator equality and equation (4.7) are proved directly from the full fiber
sums, with summability kept explicit. Definition 4.6 directly gives only the
cluster bounds at `tau`; the proof's required all-prefix strengthening is
isolated as `Definition46FinalBoundsImplyPrefixBoundsClaim` and remains open.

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

`Molecule/TopologicalReduction.lean` implements this certificate using exact
free-flight pieces. A relevant maximal piece is a global nonnegative-time
piece whose closure meets the closed horizon. This retains the outgoing germ
of a collision at the terminal endpoint. Molecular bottom incidences must
approach from strict past times, except that an initial incoming piece may
contain time zero; top incidences must approach from strict future times.
The source domain fields require `d >= 2`, lowest layer `1`, positive
diameter, and positive layer width. The atom correspondence is bijective on
collisions and only injective on selected overlaps. The existence and
uniqueness assertion of Remark 3.9 is now stated exactly in
`Molecule/CMoleculeReduction.lean`. Its candidates carry genuine reduction
certificates and its uniqueness relation is complete molecule-data
isomorphism; the equivalent nonempty-subsingleton quotient interface is
proved. The claim itself remains an unproved specification because finite
reconstruction and rigidity are not yet available. In particular, Definition
3.8 gives no semantics for initial links even though the literal whole-molecule
isomorphism preserves them, and its closed layer windows require a separate
boundary-rigidity argument.

### 3.6 Exceptional sets and flow maps

Represent the regular domains explicitly. For O-dynamics, the interface for
Proposition 1.2 should provide the single closed null set `Z`, invariant flow
on `D_N \ Z`, uniqueness, absence of simultaneous collisions, the uniform
collision bound, measure preservation, and the pointwise semigroup law on that
domain. The printed diffeomorphism clause needs a separate
differential-topological realization, described below; a measurable
equivalence alone must not be labeled as that clause.

This interface is implemented in `HardSphere/OriginalFlow.lean`.
`OriginalCollisionAtPair` uses the contact trigger and equation (1.2) without
Definition 3.7's later sign or exactly-two clauses. The no-simultaneous field
is therefore a genuine Proposition 1.2 conclusion. The flow certificate uses
a measurable equivalence for transport and exact measure preservation. The
global collision bound counts these Definition 1.1 collision times. Equation
(1.3) is represented pointwise by a derivative within nonnegative real time;
the separate interval-affine predicate is retained only as a derived target
once local finiteness of collisions is available.

The smoothness interpretation was checked against Alexander's primary
source. Alexander removes singular collision states and forms a manifold by
identifying incoming and outgoing momenta at ordinary collision boundary
points. His local diffeomorphisms are maps on that glued manifold. On the
paper's literal left-continuous representative in the unglued ambient phase
space, a fixed-time map generally jumps across the hypersurface of initial
states colliding exactly at that observation time. Consequently, requiring a
smooth ambient extension at every point of `D_N \ Z` would be an unjustified
strengthening, not a faithful formalization of the cited construction.

`HardSphere/CollisionQuotient.lean` constructs both the raw full-boundary
reflection quotient and Alexander's exact wall-free ordinary-locus quotient.
The latter first removes grazing states and simultaneous contact strata in
which a particle belongs to more than one contact pair, while retaining
separated simultaneous collisions. The bad set is proved closed and Borel,
the ordinary locus open and Borel, and elastic reflection is proved to
preserve that locus before the quotient is formed. Its smooth atlas, descent
of the flow, and a commuting smooth equivalence remain explicit obligations.
Until those are complete, the project records Proposition 1.2's
diffeomorphism clause as partially formalized rather than silently replacing
its topology.

`HardSphere/OrdinaryLocus.lean` proves the missing path-to-quotient carrier
bridge. Along every Definition 1.1 trajectory satisfying Proposition 1.2's
no-simultaneous-collision clause, active contacts form a matching and every
active contact is non-grazing. The non-grazing proof uses the equation-(1.2)
right limit: a zero collision coefficient would combine with left continuity
to make the allegedly colliding velocity continuous. Consequently every
regular-flow state canonically lifts to the ordinary non-overlap carrier and
projects to the set-level Alexander quotient. This still does not supply the
quotient topology or smooth atlas.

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

`Statistical/HardSphereEvolution.lean` implements the corresponding
equations (1.9)-(1.10). It restricts an ambient sector density to the literal
regular subtype, applies the inverse-flow pullback, and uses a canonical zero
extension only as an ambient density representative. The sector law is proved
equal to the pushforward of the regular initial law, with `1/N!` outside the
density. Time-zero density equality is only almost everywhere, while the
sector measures are exactly equal.

For a non-injective modified flow, equation (3.4) requires controlled fibers
and measurability. `HardSphere/ModifiedDynamics.lean` exposes the literal
fiber, a general series operator with an explicit fiberwise summability
certificate, and a separate `ENNReal` generalized nonnegative fiber sum. The
next analytic implementation should either:

1. prove finite or countable fibers on the collision strata used in Appendix
   A and define the sum with those proofs; or
2. represent transport first as a pushforward/kernel and prove that its
   density equals the paper's fiber sum for E/T.

It must not form an unqualified sum over an arbitrary set-valued fiber of an
arbitrary history rule. Semigroup declarations are allowed for O and E only
at this stage; T and general modified dynamics carry no such field.

`Molecule/AssociatedTransport.lean` specializes this interface to Definition
3.22. It keeps the Definition 3.17 prescription as a typed dependency, uses
the literal `(ellHi - ellLo + 1) * tau` duration, multiplies by the
equation-(3.8) indicator before transport, and applies the exact
`(-1)^|M|_O` sign only to the signed operator.
`Molecule/AssociatedTopologicalReduction.lean` provides a fixed local-clock
candidate for the shifted reduction at every positive `ellLo`. Its horizon and
closed layer windows are proved to reduce to the ordinary ones when
`ellLo=1`, but a carrier-level layer-renumbering equivalence with Definition
3.8 remains open. The Proposition-3.25 realization therefore keeps the
governing and shifted-reduction semantics conditional. Existence of a
certificate for a concrete trajectory and the real preimage summability
obligation remain explicit; no finite-fiber claim is inferred from the
molecule diagram alone.

### 3.8 Partial dynamics and Definition-5.3 indicators

`HardSphere/PartialDynamics.lean` implements Definition 5.1 over literal
one-based particle subsets. A full configuration is split by an exact
equivalence into the selected and complementary coordinates. The selected
partial flow is extended by freezing the complement, and both sums in (5.1)
range over the exact partial-flow fiber. Signed or otherwise general sums
carry explicit fiberwise summability. Initial segments `[s]` are proved to
have cardinality `s` under `s <= N`, and pairwise-disjoint families have both
product-space and ambient coordinatewise flow maps.

The source phrase "the same evolution rule" is not canonical for an
arbitrary history-dependent governing predicate. The implementation therefore
takes one explicit subset-indexed family of rules and a realization for each
subset. `Definition51AgreesWithGivenFullDynamics` separately states agreement
of its `[N]` member with a chosen full dynamics; no restriction or restart
theorem is assumed automatically.

`HardSphere/InteractionIndicators.lean` specializes this family to truncated
partial dynamics and implements Definition 5.3. One-layer molecules carry
their literal ambient particle set and a line-label equivalence. The molecule
reduction witness includes Footnote 7's universal exclusion of unexpected
pre-collisions. Cross-collision testing uses the union partial dynamics;
edge-level testing uses the composed dynamics and checks membership in the
two selected linear-piece time carriers.

Definition 5.3 prints an absolute history but Definition 5.1 supplies an
elapsed-time flow. The interaction context therefore carries a separate
admissible absolute trajectory and exact state agreement on the layer
interval. This is data, not a proved restart or semigroup bridge. The
governing value is proved equal to the selected union-subset rule. The
truncated-overlap predicate retains an arbitrary existential event time; the
first-event predicate is only an auxiliary definition and is not used to
strengthen clause (3b). Remark 5.4's interaction-implies-natural-overlap
theorem and the corresponding pointwise indicator bound are proved. The
underlying Definition-4.3 context still has only
one-way semantic soundness, and the associated-reduction carrier-renumbering
gap remains open. No statement of Lemma 5.5 or Lemma 5.6 is present.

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
