# Paper correspondence and interpretation notes

> **Historical record.** This file belongs to the development record and is no longer
> updated; it describes intermediate states of the work. Theorem 1 was proved on
> 2026-10-06. See the [documentation map](README.md) for the current documents.

The locked mathematical source is arXiv:2408.07818v3, SHA-256
61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed.
These notes record exact proof-organization correspondences and unresolved
conventions. They do not amend the paper or certify unproved paper nodes.

## C242: corrected regular-F finite-code corollary

Proposition 7.2, printed page 63, first derives particle/atom size bounds
before counting the choices at fixed size and rho. The integrated Track B
proof independently bounds all five raw counts from the existing corrected
ExactIsFRepresentative. It then uses bounded finite data codes and a
chosen-representative injection to prove finite literal-root fibers. This
is a finiteness corollary, not the quantitative bound in equation (7.2).
The C-atom bound is coarser than the displayed collision estimate; no
paper parameter hierarchy or logarithmic power bound is inferred.

The page-63 parenthetical prints Lambda_ell (unprimed) for the number of
clusters of a component of M_ell'. Definition 3.20(1a), printed page 31,
instead supplies the strict per-layer bound Lambda_ell'. The new line-bound
helper is proved directly from that per-layer clause. The printed
parenthetical is preserved in this record and the source header; it is not
silently certified or rewritten.

All-line coverage uses the explicit corrected-predicate lifespan conjunct,
mapped to Proposition 10.4(5), pages 96--98, rather than assuming every raw
line has an atom. The literal root set is preserved by an exact complete-data
and root-label equivalence in the sense of Definition 3.3, pages 25--27.
Nonroot labels alone are forgotten. Global label-varying finiteness, legacy
F equivalence, and error-variant finite fibers are not claimed.

## C242: signed collision integral and Duhamel representation

For equations (1.13)--(1.14), pages 5--7, Tonelli identifies the existing
iterated nonnegative gain and loss integrals with joint integrals. Their
existing finiteness certificates then justify real integrability and
Bochner Fubini. The resulting signed integral has outer velocity volume,
inner ordinary unnormalized full-sphere measure, the positive-part kernel,
and the original post-collision factors, with no additional scalar.

The interval FTC theorem from C241 composes with this exact representation
to yield the literal nested time/velocity/sphere formula (A.6), within the
complete Proposition A.1 context on pages 188--189. It applies to the existing
finite interval-classical wrapper and retains the explicit time-integrability
premise. Inner slice finiteness is only almost everywhere in partner velocity.
No general weak-solution equivalence, joint time-space measurability,
Maxwellian-to-time-integrability result or unrestricted Theorem 1 is inferred.

## C243: exact retained-boundary raw decoding

The ordinary submolecule convention of Definition 8.1(3), pages 67--68,
turns crossing bonds into free ends. The Figure-11 merge preceding (5.88),
pages 57--59, can therefore lose the status of a consumed fixed source end.
The complete all-edge normal form identifies exactly this loss, including
the unchanged empty-edge branch required by Definition 3.1, pages 25--27.

A finite set of consumed-fixed source ends is retained on the actual cut
edge carrier. The decoder changes only their forms back to fixed, and an
unconditional RawIncidenceIso proves recovery of every raw field. This is
an implementation lemma, not a new paper molecule definition. Its marks
are supplied source information, not observable from the glued target alone.
Uniqueness is proved only among marks on free nonempty cut ends; allowing
already-fixed ends would make arbitrary mark sets nonunique. Layer data,
initial-link endpoints, labels, trajectories and weighted identities remain
outside this raw-level bridge. Definition 8.3's asymmetric cut is not used.

## C243: measurable actual collision traces

For the interval-classical interpretation of (1.13), pages 5--7, the actual
time integrand in (A.6), pages 188--189, is the derivative of the real
characteristic curve on (0,T). The measurability theorem for derivatives,
zero extension and two explicit endpoint updates imply whole-real
measurability without new density regularity. The resulting integrability
iff retains the exact unordered half-open integration carrier uIoc 0 t
and leaves finite norm-integral as the remaining analytical obligation.

The Maxwellian bound in the current target is phase-AE at each time.
It cannot directly control every partner-velocity trace along one chosen
characteristic: f(s,x0+s*v,v1) need not follow the v1-characteristic.
Thus time-integral finiteness is not inferred here. An AE route would need
joint time/phase measurability, collision-map estimates and transport/Fubini
arguments; it is not yet proved and no false pointwise bound is inserted.

## C244: complete stored data and actual labels of the marked decoder

The identity-edge bottom-end equivalence preserves Definition 3.1(3)'s
literal Sym2 endpoint pairs. Layer assignments are rebuilt fieldwise from
the actual cut, because LayerData has a raw-incidence parameter despite
unchanged atom/line carriers. Neither source layers nor source endpoints
are substituted into the decoder. The existing raw isomorphism supplies
unique raw line ends first; the full endpoint square then uses the exact
bottom-end-pair/line-pair equivalence in Definitions 3.1 and 3.6. Only after
the complete MoleculeDataIso is proved is full WellFormed transported.

Actual cut labels are retained as the same embedding on unchanged lines.
Their recovery uses the existing inherited-label kernel, without imposing
consumed-free or fullness. No artificial source-pulled labeling is used.
This completes the local marked-data representation bridge for the
Figure-11 merge context, not the global weighted identity (5.88).

## C244: joint measurability from actual solution hypotheses

For the repaired finite interval-classical wrapper, continuity along each
characteristic is already derived from the differential equation (1.13).
On the literal closed-time subtype, Caratheodory's measurable-parameter
theorem combines that continuity with the existing measurable phase slices.
The inverse shear (s,z) -> (s,freeTransport(-s,z)) cancels the characteristic
transport exactly and leaves the queried time unchanged. Finiteness gives
the pointwise ENNReal.ofReal/toReal inverse, proving measurability of the
original density, not merely its clipped real representative.

This resolves the joint-measurability prerequisite identified in C243,
including empty/singleton intervals. The Gaussian collision estimates and
Fubini/transport arguments needed for AE characteristic integrability in
the (A.6) context remain unproved; no time-integrability conclusion follows
from measurability alone and no exceptional-set strengthening is made.

## C245: exact measurable collision families and Gaussian prerequisites

The (1.13)--(1.14) collision formulas retain the actual positive-part kernel,
full unnormalized surface measure and original integration order. Jointly
measurable family densities compose with the literal pre/post-collision
coordinates; the already proved Tonelli representation gives joint
measurability of the actual iterated gain and loss. The finite wrapper's
existing collision certificate then permits the real difference. No integral
estimate or outside-time regularity is added for these measurability results.

The elementary inequality norm(v) <= 1 + norm(v)^2 and the exponential
lower bound give an explicit broader-Gaussian majorant for the velocity
first moment. It supplies a genuine finite collision-kernel Gaussian integral
with the paper's normalization, without assuming the desired finiteness.
Energy conservation preserves the product of the two Gaussian factors.
Pointwise Gaussian control at one fixed position thus proves both collision
integrals finite. This pointwise hypothesis is explicit and stronger than
the source's essential bound at exceptional velocity values; it is not
substituted for (1.16).

For the source's per-time essential bound, zero extension of the restricted
density is a measurable implementation device, not extended dynamics.
Each fixed-time free-transport shear preserves phase volume and velocity.
Joint measurability makes the comparison set measurable, so Fubini exchanges
the two AE quantifiers. For each fixed terminal time, the result controls
the original density on AE phase points and AE times in the exact Icc 0 T.
The finite time integral follows from this bound and volume(Icc 0 T) =
ofReal T, including empty and singleton intervals. This density result is
not a bound for the collision term in (A.6).

The next AE collision estimate must first extract good position slices of
ONE density bound, then use the fixed-normal volume-preserving collision
map on the velocity PAIR. An independent two-position AE event cannot be
restricted to the spatial diagonal. No AE result may be promoted to every
characteristic or a common exceptional set for all times without a separate
argument. Full (A.6) under the existing hypothesis package remains open.

## C246: AE collision control and the actual signed Duhamel consequence

The source (1.16) bound is first disintegrated into a good-position set and
velocity-AE estimates. Both factors are evaluated at this SAME position.
The ordered velocity-pair event is pulled back by the fixed-normal collision
map, and the exact energy identity preserves the Gaussian product. The
good-position set precedes the universal normal quantifier. The later
normal/velocity-pair AE exchange explicitly proves the comparison set
measurable; reverse Fubini from position/velocity AE to phase AE also supplies
its measurable set. Neither step restricts two spatial coordinates to a
diagonal or intersects uncountably many exceptional sets.

The majorant retains the actual positive kernel and unnormalized full-sphere
integral. Its value is finite for positive b, measurable for arbitrary b,
and independent of density, position and time. Actual nonnegative gain and
loss bounded by this same M have absolute difference at most M.toReal, not
twice M.toReal. The existing global finite-certificate family is retained
only where the real collision operator must be named; the preceding AE
finiteness result does not silently supply it at exceptional points.

For the repaired finite interval-classical interpretation of (1.13), those
global-in-phase certificates are already available at each admitted time.
The interval operator forms the actual Q only on Icc 0 T and is zero
otherwise. Joint measurability, fixed-time transport measure preservation
and Fubini give an AE characteristic bound by a constant velocity majorant.
On volume.restrict(uIoc 0 t), that real constant is integrable. Thus the
time-integrability premise of the existing characteristic FTC is genuinely
discharged for AE phase point. Its signed-integral representation gives
the literal (A.6) formula at every permitted target time, with no new
analytical hypothesis beyond the existing finite wrapper and (1.16).

This closes the AE route left open in C243--C245. It does not give every-point
IntervalMildBoltzmannSolution, a time-uniform exceptional phase set, the
general solution-class equivalence or the Bol-norm/gradient bound (A.5).
The paper's b = 2*beta coefficient, backward position x-(t-s)*v, all density
values, the positive kernel and the nested time/velocity/full-sphere order
are retained exactly.

## C247: velocity cancellation and the remaining spatial obligation

The exact C246 Gaussian collision majorant is now velocity-integrable by
a genuine two-velocity Gaussian first-moment argument with the original
full-sphere positive-part kernel. Disintegrating the phase-AE comparison
then supplies gain/loss velocity integrability at AE positions. Exact
collision exchange gives cancellation there; Fubini to whole phase space
continues to require its separate global integrability.

The new finite-interval mass proof uses the actual AE (A.6) identity, not
an invented every-point mild representative. Mixed time/phase integrability
supplies both required integral interchanges and AE-time collision
integrability after the inverse characteristic shear. Initial normalization
supplies initial real integrability in the unitMass specialization. Thus
the old auxiliary summand, per-position gain/loss and all-real-time
hypotheses are no longer required by this new consumer. The genuine mixed
integrability input remains explicit: no finite spatial integral follows
from a position-independent velocity Gaussian. This does not prove (A.5)
or unconditional mass conservation from the full paper assumptions.

## C248: exact transport and the scalar spatial-mass frontier

Physical all-label piece maps transport the full inherited-label kernel.
Pulling labels onto chosen isomorphic data carriers yields an actually
qualified, descending regular sequence with the identical roots function.
The same literal forest then realizes the new first piece, and the actual
forward constructor returns the same corrected fixed-root quotient class.
This is not invariance under arbitrary unchanged-label root-only choices.

The actual positive-part collision operator now satisfies an extended
whole-phase absolute bound linear in totalMass, with coefficient
4 * sphereMass * ofReal A * gaussianFirstMoment b d. Its coefficient is
proved finite in every dimension for positive b. The scalar time integral
of totalMass being finite therefore implies actual mixed Duhamel
integrability and the conditional mass identities. This scalar condition
has not been inferred from initial normalization; no spatial integration
of a velocity-only bound or circular mass argument is used.

## C249: the initial-forest factor and localized mass prerequisites

The existing full-support forest on fixed H0 injects into an actual parent
function; exact pair recovery gives the bound |H0|^|H0|. Choosing H0 inside
a supplied finite label set P at fixed size s0 and then its literal forest
has at most choose(|P|,s0)*s0^s0 choices. This is exactly the initial H0/L
factor of Proposition 7.2 part 4, not its other molecule factors.

Exact weighted collision exchange followed by faster-speed Gaussian
absorption controls exponential-velocity-weighted gain by the actual
spatial density. A polynomial spatial weight with dimension-plus-one
decay is genuinely integrable, tends to one as its scale vanishes, and
obeys a proved exponential translation bound. Finite spatially weighted
mass follows from the essential Gaussian estimate. None of these results
alone supplies the solution's Volterra inequality or unweighted mass
propagation. The auxiliary weight is not a replacement for the Bol norm.

## C250: normalized mass closure in the existing classical interval route

The former scalar time-mass premise is now derived. Actual Duhamel gives a
gain lower-integral upper bound using the positive part of integrable Q,
without assuming gain time integrability. Spatial localization, the exact
uniform shifted-gain bound and Tonelli produce a genuine Volterra inequality.
A scalar comparison with two primitives needs no continuity of the mass
function. Its bound is uniform in localization scale; Fatou then controls
the actual unweighted mass and proves finite scalar time mass. The existing
collision-cancellation theorem finally gives totalMass(f t) = 1.

Only the existing finite interval-classical wrapper, positive Gaussian
parameter, essential Gaussian bound, initial normalization and permitted
time remain in the final theorem. No general weak/classical solution
identification or (A.5) follows. The repaired Theorem-1 convergence target
and physical/external-input boundaries are unchanged and still unproved.

## C251: actual normalization and error integrability before convergence

The normalized interval mass theorem now gives real density integral one
and whole-phase collision integrability/cancellation without added mass
premises. The repaired target's exact 2*beta essential bound yields a
probability wrapper whose function is definitionally the actual f t.
Every literal labeled tensor product is normalized, including N = 0.

The comparison multiplied by the unchanged non-overlap indicator has
integral at most one. Combined with the actual original-flow correlation's
finite integral, this proves genuine real correlation-error integrability
independently of the desired rate. Its extended counterpart is finite using
the proved AE finite-density bridge. The target is now equivalent to the
ordinary absolute-integral inequality alone. That numerical inequality,
its uniform threshold, (A.5), and the general source solution-class bridge
remain open; no definition, normalization or external-flow boundary changes.

## C252: exact primitives between (A.7), (A.9), and singular comparison

The actual positive kernel obeys the source's inverse-square-root time
bound after half-Gaussian absorption. An explicit incoming displacement
shell gives the exact remaining Gaussian tail. Ordinary Euclidean lattice
neighborhoods are finite, and the actual shifted weighted density is bounded
by nearby pointwise local suprema under the existing explicit cover premise.
The literal singular Volterra kernel and bounded-input product are genuinely
integrable; a discounted supremum proves exponential comparison without
continuity of its scalar input.

These dependencies do not supply the actual Bol-norm Volterra inequality.
In particular an AE-phase bound cannot be put under an ordinary pointwise
supremum. The current characteristic solution also does not supply evolved
phase continuity or measurable, preliminarily finite time-dependent Bol
norm. No such premise or all-dimensional ball cover is silently introduced.
Thus (A.5) and its gradient part remain open, alongside the main estimates.

## C253: composing lattice and dyadic summation with actual source inputs

The actual incident-pair carrier is explicitly equivalent to displacement
and target center. Its finite multiplicity is the true Euclidean lattice
ball cardinality, bounded by an integer coordinate box without replacing
the ball. This yields an exact Bol-norm double-sum identity and polynomial
bound. Actual dyadic Gaussian-polynomial summability then controls the
literal radius-2^n+2 triple sum by a proved finite coefficient times bolNorm.
The extended inequality does not require or imply a finite Bol norm.

The explicit weight 2*beta-beta/(T+1)*t retains all permitted numerical
dependencies, starts at the actual 2*beta initial joint bound and inherits
the source essential bound by monotonicity. Its positive decay rate gives
the actual kernel's gap estimate. Neither evolved phase continuity nor
the actual Bol-norm Volterra inequality is assumed or derived here.
The unchanged unit-ball cover holds exactly for d <= 4; the high-dimensional
source-faithful route, (A.5), its gradient part and convergence remain open.

## C254: actual shell coverage and the one-density kernel chain

A least dyadic upper index supplies genuine displacement coverage, with
the low shell explicit. The actual incoming displacement therefore yields
both characteristic bounds needed by the nearby-cell estimate. The
one-density kernel/localization theorem now consumes that derived index;
its exact exp(c/(8*T)) factor handles the low shell without deleting it.
The positive gap, Euclidean cover and arbitrary outgoing velocity remain
explicit, with no assumed finite norm or pointwise Maxwellian bound.

Separate actual gain/loss identities give the exact partner and difference
Gaussian factors of (A.7). Collision energy is used only for the outgoing
pair; the incoming positive kernel is never declared invariant under that
collision map. ENNReal identities retain infinite values without real
totalization. Full product/time-integral majorants and (A.5) remain open;
the next AE-factor bridge must prove each individual bound directly.

## C255: actual individual-factor bounds and the characteristic AE bridge

Both individual collision weights now follow directly from the source
essential bound, first at one good position and then for the actual
collision pair. The normal-dependent exceptional pair sets are retained;
the proof never extracts individual bounds from an A-squared product.

The reverse-Fubini measurable event and exact product associator permit
the measure-preserving free-transport shear to act on the full phase
point. This is the required bridge for the literal x-r*v position. The
result discharges the one-partner input in both gain and loss localizers,
at AE phase/partner/full-sphere scope. One A and the exact incoming
positive kernel are retained. The nearby-cell sums still use the original
ordinary local supremum; no AE-to-pointwise upgrade is claimed.

Actual partner/sphere integration is the next dependency. It does not
by itself resolve the ordinary-supremum representative/regularity seam,
actual time-norm measurability, its preliminary finite bound or (A.5).

## C256: actual collision integrals and an optional exact local-sup bridge

The partner Gaussian and full unnormalized sphere have now been integrated
in their original order. The resulting AE gain/loss estimates keep one A
and the exact nearby dyadic sum. A local genuine finiteness certificate
allows the real signed collision operator, whose absolute value is bounded
by their sum with factor two. Infinite localization sums remain valid.

A separate conditional theorem identifies the ordinary closed-cell local
supremum with its restricted essential supremum under explicit weighted
lower semicontinuity on that exact cylinder. Its positive-volume proof
includes the boundary and dimension zero. This is not an assumption added
to the solution or an assertion that all source data have full-phase
regularity: the source controls a spatial gradient, not velocity continuity.
A faithful universal pointwise/representative route remains necessary.

The actual Theorem-1 solution/weight specialization and the numerical
summation coefficient are next; time integration and full (A.5) stay open.

## C257: source-compatible initial spatial regularity and actual collision inputs

The exact repaired initial assumptions yield continuity in position at
EVERY fixed velocity, first for the real representative and then for the
original finite ENNReal density. Thus the initial ordinary local supremum
equals an ordinary velocity supremum of spatial essential suprema.
This does not discard velocity-null spikes or impose velocity regularity.

The actual solution and source essential bound now discharge the entire
analytic input list of the AE collision localizer under the explicit
decreasing schedule. The lattice-summed numerical coefficient is finite
and its positive-gap factor exactly equals the scalar r^(-1/2) kernel.
These facts do not yet give an ordinary pointwise collision/Duhamel norm.

Generic parameterized essSup measurability is unconditional. In contrast,
ordinary time-norm measurability under full-phase local lower
semicontinuity remains an optional conditional result: that regularity
is not an initial source assumption and has not been derived.
The faithful fixed-velocity null-set geometry and evolved spatial
regularity remain open; genuine free-transport localization is underway.

## C258: the actual ordinary-norm free term is closed

Genuine free-transport dyadic coverage and weight decrease now bound
EVERY shifted phase point, then the original ordinary local supremum
and actual lattice sum. No velocity continuity, phase lower
semicontinuity, essential bound, mass or presumed finite norm is used.
The coefficient keeps the exact low shell and is uniform in the gap.

For the actual repaired initial datum the bound follows from its
unchanged joint density/gradient assumption, and the explicit coefficient
covers the whole closed time interval, including t = 0 and T = 0.
The nonlinear Duhamel and gradient estimates remain separate obligations.

The first-outgoing fixed-incoming null-set geometry is now genuinely
proved in C259 scratch via polar coordinates and an orthogonal scalar
coordinate. Its every-velocity / AE-position collision consumers are
under integration; no velocity-fiber restriction is used.

## C259: actual fixed-incoming geometry and the universal-velocity bound

The polar/orthogonal-coordinate null-set pullback and every-fixed-velocity
gain/loss/real-Q consumers are now promoted. The proof constructs the
first outgoing velocity pullback from the actual full-sphere polar
identity, not from a restriction of velocity-pair preservation to a
fiber. Positive radial density is removed only away from zero; signed
radii and measurable-null-set Fubini justify the actual integration order.

Only one outgoing weighted factor is bounded by A; the other remains
under the ordinary local supremum. Every fixed incoming velocity is
retained BEFORE the AE-position event. The real operator uses its actual
local finiteness certificate and exactly factor two. No every-position
or ordinary finite-norm consequence is inferred without its missing
spatial representative and evolution argument.

The next source-compatible route uses spatial regularity and actual
characteristic continuity, never velocity continuity. C260 frozen scratch
proves conditional time-norm lower semicontinuity by moving an interior
cell witness along a characteristic. C261 separately proves only the
TWO-dimensional second-outgoing null pullback; its rotation invariance
does not supply the still-missing higher-dimensional hyperplane averaging.

## C260: spatial-only time regularity and the actual source consumer

The original norm's time lower semicontinuity is now promoted under
explicit evolved SPATIAL lower semicontinuity, with characteristic
continuity derived from the actual finite interval equation. A closed-cell
threshold witness moves first to the interior at the same velocity,
then along its fixed characteristic. No joint continuity or velocity
regularity is inferred. Infinite norm values and the exact time subtype
are preserved.

The actual repaired Theorem-1 source gives the every-fixed-velocity
AE-position collision bound without regularity assumptions. Only the
separate ordinary collision supremum corollary assumes spatial lower
semicontinuity of the actual weighted absolute Q. Neither evolved
spatial premise has been proved.

The next non-circular comparison uses weighted phase-essential spatial
translation differences. The initial modulus is now proved in frozen
scratch by actual mean value and the unchanged joint gradient bound.
The original collision difference has a genuine four-term integral
majorant, which may still be infinite. Uniform essential boundedness,
the dynamical comparison and the exact-representative upgrade are
separate obligations, not presumed consequences of these identities.

## C261: non-circular initial and preliminary spatial-translation bounds

The actual JOINT gradient assumption now yields the original initial
weighted spatial increment bound ofReal B0 * ofReal(norm(h)), by the
genuine derivative and mean value, with only the literal cover explicit.
The real bound keeps max B0 0 exactly; no sign, C1 or velocity regularity
is silently imposed. The source essential bound separately proves the
evolving weighted PHASE ESSENTIAL increment is uniformly at most 2A.
Both original density values are shown finite before real conversion.
This provides preliminary comparison boundedness, not a modulus as h
tends to zero and not an ordinary-Bol-norm bound.

The actual signed collision difference is now a genuine four-term
integral, with subtraction justified using both original complete
integrabilities. No mixed term is inferred integrable from the sum.
The extended four-absolute-term majorant is allowed infinite until
the separate weighted Gaussian estimate is proved. The planned
Volterra comparison must still use the actual translated Duhamel
identity and actual time measurability, with all AE quantifiers checked.

## C262: actual collision differences and all analytic time inputs

The actual phase-essential collision difference now has the genuine
linear-in-increment estimate with coefficient 4*A*D and the full-sphere
Gaussian integral. Its square-root gap is isolated exactly, without
ordinary norms, covering, dyadic localization or a horizon exponential.
Both physical collision certificates stay inside the principal AE
event; the global essential-supremum form names them explicitly.

The actual essential increment is time measurable on the closed interval,
has a source-derived finite real bound, and its half-singular time product
is genuinely integrable. The spatial Duhamel difference also follows
from two derived time integrabilities and the actual translated phase
event. These pieces still need to be composed into the true Volterra
inequality; none is a premise asserting that desired inequality.
The diagonal time endpoint is measure zero, not a pointwise zero bound
on the collision difference.

Separately, actual full-sphere rotation proves second-outgoing null
transport and Gaussian gain finiteness at each fixed velocity in dimension
TWO. The general tangent derivative is computed and its surjectivity
proved away from zero tangential displacement. This rank result is not
an available manifold chart or high-dimensional measure-null argument.

## C263: the actual essential spatial modulus is propagated

The original source inputs now imply the actual spatial-increment
Volterra inequality, with no desired inequality or evolved regularity
as a premise. Joint measurability and genuine Fubini supply a one-sided
essential-supremum/integral comparison. The diagonal integration time
is removed using restricted-measure equality before positive-gap
estimates; actual singular-product integrability and finite essential
values justify the exact real conversion.

The existing singular comparison then proves D_h(t) bounded by
ofReal(2*max B0 0*exp(rho*t))*ofReal(norm(h)), with the actual finite
collision coefficient defining rho. This is phase-essential spatial
Lipschitz propagation, not continuity of original values or the literal
all-velocity ordinary Bol norm. The next representation bridge must
retain arbitrary measurable velocity dependence and explicitly prove
a.e. equality. Initial joint regularity, the explicit lattice cover
and all source collision normalizations are unchanged.

## C264: exact slice representatives and actual evolution congruence

The phase-essential modulus now gives a UNIQUE Lipschitz spatial slice
representative for AE velocity at each fixed physical time. The genuine
full-support/McShane construction preserves the exact Lipschitz constant.
Joint measurable selection, nonnegative density realization and original
exceptional-value identification are not automatic and remain separate.

Phase-AE replacement preserves the actual nested collision gain/loss
before any finiteness transfer. With explicit candidate joint closed-time
measurability and physical collision domain certificates, it also
transfers actual time integrability and the AE Duhamel formula from the
source, without assuming candidate dynamics. This is not every-point
classical/mild solution equivalence.

A.9 and free transport now localize with EVERY velocity outside spatial
essSup, without evolved regularity. The true fixed-v gain has the same
one-A spatial-essential localization by substituting postPartner into
the arbitrary-u localizer BEFORE measurable Fubini. No general second
outgoing null map is used. These expressions are neither phase ESS nor
the ordinary Bol norm; their comparison and finite evolution remain open.

## C265: constructed fixed-time physical representatives

Actual normalized small-ball averages now prove joint phase measurability
of the spatial Lipschitz representative. True one-Lipschitz clipping to
[0,max A 0] and exact Gaussian cancellation yield a finite nonnegative
density with a pointwise Gaussian cap, while preserving the source phase
AE class and weighted spatial Lipschitz constant. Actual unit mass and
every-point physical collision finiteness are proved for this candidate.

This is fixed-time existence, not time-joint selection or equality of
original exceptional values. For time selection, product-null equality
could lose exceptional time slices. The next exact route uses a countable
dense set of admitted times and actual characteristic continuity before
extending a closed inequality to all times. No velocity continuity enters.

The spatial-essential loss and full Q localization are now proved with
unchanged all-velocity local carriers, actual certificates and factor two.
Finite unweighted ordinary norms and full (A.5) remain separate.

## C266: every-time joint candidates and lossless localization

Actual characteristic continuity now upgrades a countable dense-time
intersection to one velocity full-measure event supporting ALL admitted
times. The selector takes a null hull only in velocity, not time/velocity,
and proves joint measurability by real ball averages and Caratheodory.
Inverse shear and variable-weight clipping construct a time-joint
physical candidate, phase-AE equal at EACH time, with unit mass,
finite Gaussian values, uniform spatial Lipschitz bound and actual
collision finiteness everywhere. Candidate dynamics is not assumed.

Pointwise Gaussian and spatial Lipschitz factors prove actual Q spatial
regularity with its physical certificates explicit. Finite weighted-real
spatial regularity proves the exact original Bol-norm representation
with EVERY velocity outside spatial essSup, but not finite norm values
or equality of norms of merely phase-AE densities.

Actual auxiliary exponential lattice sums are finite under a uniform
cell cap. Their exact Euclidean neighborhood convolution has a finite
dyadic coefficient uniform as lambda tends to zero. Counting-measure
monotone convergence recovers the original arbitrary unweighted sum,
including infinity. Temporal measurability and the true uniform
weighted Volterra estimate must still be proved before using this
localization to claim ordinary-norm propagation. The source solution
and candidate are not identified at exceptional velocities.

## C267: actual candidate integrability and characteristic continuity

Actual candidate Gaussian bounds now supply collision time integrability
at EVERY phase point, independently of AE time-integrability transfer.
The true fixed weight reserve beta/(T+1) gives spatial Lipschitz
continuity of that time integral after both original integrals are
proved integrable. An original-source candidate retains its EACH-target
phase-AE Duhamel identity with these derived pointwise analytic properties.

The actual all-velocity spatial-essential cell expression is now time
lower semicontinuous without evolved spatial or velocity regularity.
Closed/open unit cells agree spatial-AE by genuine sphere nullity;
open moving cells and characteristic continuity supply the topology.
Actual Q also satisfies a uniformly weighted lattice collision bound,
and pointwise Gaussian candidates have genuinely finite preliminary
weighted ordinary-cell sums. No finite unweighted norm is inferred.

A synchronized common velocity event is now retained by the measurable
selector. Uniform spatial Lipschitz control upgrades AE sequential
convergence to every position. The original characteristic continuity
therefore yields a constructed candidate continuous along EVERY
characteristic, including zeroed velocities. This is a separate
existential construction from the Duhamel candidate: transfer and
pointwise integral estimates must be reapplied to the SAME witness.
No equation or ordinary-norm equality of phase-AE representatives follows
merely from these continuity statements. Full (A.5) remains open.

## C268: genuine general-dimensional null transport and one shared candidate

The actual second-outgoing fixed-incoming map now preserves null
pullback in EVERY d>=2. A rational homogeneous normal involution has
an explicit inverse outside a proved null line and hyperplane. Genuine
differentiable-image nullity gives its ambient measure result; exact
polar coordinates and positive homogeneity transfer it to the full
sphere. The complementary-projection identity and first-outgoing
null transport close the second map without a coarea premise or an
invalid fixed-fiber restriction. The previous beyond-d=2 obstruction
is resolved. This does not itself prove a density or ordinary-norm bound.

One actual continuous candidate now carries ALL the stated topology,
normalization, Gaussian, spatial-Lipschitz and finite auxiliary-sum
properties together with its rederived AE Duhamel dynamics. Its ambient
zero extension is pointwise equal on each admitted time slice, not
merely phase AE. True characteristic primitive continuity synchronizes
the equation to one AE-velocity event supporting every admitted time
and every position. Positive-scale weighted-norm singular-time L1 is
also genuine. Different existential witnesses are no longer combined.

The remaining velocity quantifier is still AE. The next source route
uses both outgoing null maps for EVERY-fixed-incoming gain and loss
frequency estimates. The incoming density factor in loss is retained;
compact characteristic continuity must bound it before actual time
integrability and FTC. Uniform nonlinear weighted evolution, the
original every-velocity bridge, finite unweighted norms and full (A.5)
remain separate obligations. The literal d<=4 cover obstruction remains.

## C269: original every-velocity dynamics and non-circular preliminary bounds

The ORIGINAL solution now satisfies actual Duhamel equality at EVERY
fixed velocity and AE position at each admitted time. Both outgoing null
maps give Gaussian gain and partner-frequency bounds, while actual
incoming density remains in loss. Compact characteristic continuity
bounds that density BEFORE proving real collision time L1 and applying
FTC. The velocity quantifier is genuinely universal; the spatial
exception can depend on velocity and target time.

Dropping nonnegative loss after actual L1/FTC yields the original gain
upper bound. An exact positive Gaussian reserve absorbs the true kernel
with its full sphere measure and A squared amplitude. The original
JOINT initial norm, through the explicit literal cover, supplies the
initial pointwise cap. Thus original-source all-v/spatial-AE Gaussian
preliminary control is now proved at a FIXED 0<gamma<2*beta.
Its coefficient need not equal the original essential amplitude A.

These bounds give finite positive-scale spatial-essential lattice sums,
time measurability and actual half-singular time L1 for continuous
eta(s)<=gamma. They do not give scale-uniform bounds or cover a schedule
attaining 2*beta at zero. The original closed-cell Duhamel inequality
is now proved with every velocity outside spatial ESS; its Q-side
uncountable supremum is only an upper envelope, not asserted measurable.

For spatial increments the fourth polarized background factor is the
incoming density, so phase ESS alone cannot supply A at arbitrary v.
The exact new generic collision estimate instead uses the proved all-v
spatial-AE amplitude Astar and keeps 4*Astar*D. Actual outgoing velocities
are substituted before measurable parameter-position Fubini; no
uncountable common-velocity event is taken. Next, genuine measurable
dyadic density majorants must yield uniform weighted evolution before
weight removal. Ordinary norm/gradient propagation and full (A.5) remain
open, as do every-point source/candidate equation bridges.

## C270: genuine uniform spatial-essential density propagation

The reserved schedule eta(t)=(beta+oldWeight(t))/2 starts at 3*beta/2,
stays above target beta, and admits the exact positive decay
beta/(2*(T+1)). Thus C269's fixed gamma<2*beta preliminary control is
valid uniformly from time zero. Original closed-cell Duhamel and the
true physical dyadic density majorant now yield actual weighted
lattice/time evolution. Restricted-time measurability is proved BEFORE
Tonelli; no measurable uncountable Q-supremum premise is inserted.

Actual finite positive-scale norms and singular-time L1 precede the
real comparison. The derived Gronwall bound loses its preliminary
scale-dependent constant, giving a bound uniform in lambda. Exact
reciprocal-scale monotone convergence then proves the UNWEIGHTED
all-velocity spatial-essential density sum finite at the original beta.
For a zero horizon the argument uses the original initial equality
and JOINT norm. It never collapses an infinite norm/coefficient via
toReal to prove an analytic bound.

The actual all-v spatial-essential increment now has time LSC,
finite preliminary size, half-singular L1 and genuine original
Volterra evolution. It keeps the actual all-v Gaussian amplitude C,
not original phase-essential A, and both true time integrabilities
before Duhamel subtraction. Propagating this modulus and constructing
every-v representatives remain separate next steps. Ordinary spatial
supremum and actual-gradient bounds, complete (A.5) and Theorem 1
are still unproved. Literal cells, explicit hcover, original input
dependencies and all normalizations are unchanged.

## C271: a genuine all-velocity representative with ordinary density norm

The initial JOINT density/Euclidean-gradient bound now supplies the
literal all-v spatial-essential initial increment. Genuine original
Volterra evolution and finite/time-measurable preliminary control give
the propagated modulus; every generic premise is discharged by the
actual source. The final coefficient is uniform in time and shift and
uses the genuine all-v reserve amplitude C, not original phase A.

Spatial shift-position Fubini is carried out at each fixed velocity.
Unique Lipschitz slice representatives therefore exist at EVERY v.
Unmasked normalized spatial ball averages converge to the SAME chosen
weighted-real representative at every v and x and prove joint
measurability; no bad-velocity mask or new regularity is inserted.
Actual finite original values justify every-v AE reconstruction after
Gaussian unweighting. The resulting single nonnegative q has all
representation, finite-point, Gaussian and weighted-Lipschitz fields.

The exact closed-unit-cell support bridge then identifies q's ORDINARY
Bol density norm with the ORIGINAL all-v spatial-essential lattice sum.
C270 bounds that sum, so this q's ordinary density norm is genuinely
finite. Neither q existence nor its norm is an assumption.
This fixed-time source construction does not identify original
exceptional point values or yet provide a time-coherent equation.
Generic each-v collision congruence and same-q characteristic continuity
are now proved, while actual spatial-gradient propagation and the full
(A.5)/Theorem-1 conclusion remain separate open frontiers.

## C272: one exact-initial, pointwise-Duhamel density representative

The unchanged source now produces one time-coherent all-velocity q
retaining C271's finite ordinary density Bol norm. Unmasked common-
parameter ball averages give restricted time/phase joint measurability.
Actual per-velocity collision congruence and measurable time-position
Fubini transfer genuine original collision time-L1 BEFORE Duhamel.
Positive Gaussian reserve gives actual collision-integral spatial
continuity; full spatial support extends the identity to EVERY x for
EVERY v and admitted time. The reserve beta/2 is internal; the final
density norm remains at beta. The actual zero-time formula and finite
real inverses give the ORIGINAL initial density pointwise exactly.

The SAME q also has actual mass one, physical collision finiteness and
every-characteristic continuity. Rademacher supplies actual spatial
Frechet and Euclidean gradient derivatives spatially AE at EACH time
and EACH velocity with weighted norm bounded by K. This is not an
everywhere derivative theorem or a summable gradient Bol-norm bound.
Actual derivative-field measurability, differentiated physical
identities, full (A.5) and general solution-class equivalence remain
open. No original exceptional-value identity or Theorem-1 convergence
is claimed. The explicit literal cover restriction is unchanged.

Work and the existing ten-minute heartbeat are paused for the user's
account switch after the C272 checkpoint. C326 is unverified failed-
compile scratch; C327 is design only. Neither is production evidence.

## C273: actual collision continuity and a measurable genuine gradient

The source's positive collision kernel and full sphere are unchanged.
At a fixed outgoing velocity u, characteristic continuity alone follows
the wrong spatial curve for an incoming velocity v. Uniform spatial
Lipschitz control corrects this explicitly: compare with the u-
characteristic through the target point, whose spatial distance tends
to zero. This proves continuity along the actual incoming curve at EACH
of the four collision velocities, with no velocity regularity premise.
Separate finite Gaussian gain/loss caps give a genuine integrable signed
majorant. Product-measure dominated convergence proves actual collision
continuity; within-interval FTC then makes C272's SAME q classical.

Coordinate quotients at positive radii 1/(n+1) give a canonical jointly
measurable vector field. Real limsup measurability needs no parameter
topology or measure. Genuine differentiability gives its coordinate
limits before the Riesz identity identifies the actual Euclidean
gradient. Each-time/every-v Rademacher events suffice; there is no
common uncountable event or nondifferentiable-value interpretation.
The original source discharges every construction input for SAME q.

The four polarized actual collision-increment terms also now satisfy
the exact neighboring-cell dyadic estimate with coefficient 4*C and
radius 2^n+2. Position-dependent velocity suprema are introduced before
the existing arbitrary-velocity localizer, never extracted from an
aggregate identity. A measurable Gaussian envelope, not a measurability
claim about ordinary local suprema, supports physical integration.
This local input still needs time evolution and lattice-summable
gradient comparison. AE gradients and a global K do not prove full
(A.5), and a characteristic-classical representative does not resolve
the paper's unspecified general solution convention.

## C274: preserve the target weight and local initial gradient mass

The representative used by C273 has an explicitly proved stronger
Gaussian cap: transfer the original EVERY-v spatial-AE estimate at
gamma to the SAME spatially continuous q using full support. Its finite
coefficient is reconstructed only afterward. Gamma=3*beta/2 supplies
reserve ABOVE beta; starting below beta and finishing at beta/2 would
weaken the target and is not the route taken.

Static translation preserves ordinary density-norm finiteness up to
the exact finite Euclidean-neighborhood cardinality. Both finite point
values precede real-increment reconstruction, giving actual fixed-shift
increment norm finiteness without a desired increment premise.
The initial O(norm(h)) estimate is separate: LOCAL mean value on each
displacement ball retains the neighboring sum of actual derivative
cells. That sum is finite from the ORIGINAL JOINT initial bound before
real conversion, and exact lattice multiplicity then gives a summable
bound with coefficient uniform for bounded shifts. No global K is
mistaken for spatial summability.

These inputs do not yet give evolved increment-norm comparison or the
actual gradient Bol bound. The ordinary-norm derivative-limit step must
retain a valid actual-gradient representation bridge; arbitrary limsup
values at nondifferentiable points cannot silently replace the target.

## C275: actual increment evolution without an inferred finite norm

The ordinary closed-cell increment Duhamel bound is now summed on the
UNWEIGHTED integer lattice. Each actual increment cell is time lower
semicontinuous using its genuine shifted characteristic. This proves the
countable dyadic majorant measurable before Tonelli; no uncountable
supremum measurability is supplied as a desired scalar hypothesis.
Exact multiplicity, full sphere and factor 4*C survive the summation.

A useful stronger existing fact is retained explicitly: C270 bounded the
ORIGINAL reserved-weight spatial-essential density sum BEFORE lowering
the target to beta. Its exact ordinary/essential bridge therefore gives
the SAME q a uniform ordinary norm at the actual reserved schedule.
Higher-weight summability is not inferred from a lower-weight norm and
a Gaussian cap. Static true increment bounds give finite ordinary norms
before real conversion, and actual time measurability supplies genuine
half-singular product L1. The initial LOCAL O(norm(h)) norm is propagated
through only the true free-transport term.

Uniform small-shift nonlinear propagation is the next assembly, not yet
a C275 conclusion. Its eventual gradient passage must retain the paper
carrier and a genuine derivative bridge; spatial-AE gradients, arbitrary
nondifferentiable limsups and an unjustified upper Fatou step do not
establish an ordinary gradient norm or everywhere differentiability.

## C276: genuine norm propagation and the exact gradient boundary

Actual small shifts now have a uniform ordinary Bol estimate linear in
their norm, using the proved unweighted Volterra equation, finite SAME-q
reserved-weight norm, genuine half-singular time L1 and scalar Gronwall.
The source coefficient is independent of shift and time. T=0 uses actual
initial equality; beta is retained by a proved weight comparison.

Actual coordinate normalization cancels only a finite positive real
radius. At differentiability points those quotients converge to true
gradient coordinates; elsewhere the EXISTING mathlib totalized gradient
is zero. A pointwise LOWER-liminf comparison, original closed-cell sup,
genuine counting-lattice Fatou and exact finite-coordinate sum therefore
bound this literal gradient-function norm by d times the increment
coefficient. No upper-limsup Fatou claim is used.

The full original-source representative theorem now keeps every prior
field for ONE q and appends actual small-shift and finite totalized-
gradient norm bounds. This is not a proof of every-point differentiability
or of a norm bound for the unmasked canonical limsup field at bad points.
Original initial regularity expressly requires real derivatives at every
point, so the new numeric theorem must not silently discharge a stronger
classical (A.5) interpretation or an arbitrary legacy gradientBound.

The next exact prerequisite is genuine physical-Q differentiation under
explicit true spatial derivatives. Its Gaussian derivative envelope and
joint measurability can be proved without derivative/velocity continuity.
Deriving every-point derivatives for the actual q still needs a true
evolution/limit and representation bridge; Rademacher cannot supply
a derivative at an arbitrarily fixed position for differentiation
under a collision integral.

## C277: true physical-Q derivatives are conditional, not inferred

The signed physical collision operator now has an ACTUAL spatial
HasFDerivAt theorem under explicitly genuine derivatives and Gaussian
density/derivative bounds. The derivative is the full four-term CLM
integral; collision energy gives the exact 4*A*B incoming Gaussian
envelope. Actual physical finiteness, joint derivative measurability
and integrability precede differentiation. No derivative continuity,
velocity continuity or desired integral identity is a premise.

The derivative-field measurability bridge uses the existing canonical
gradient only at genuine derivative points, then the exact continuous
Riesz map identifies the SPECIFIED field. It works with arbitrary
measurable parameters and no parameter topology.

Two actual densities have a separate exact polarized collision
difference, with both physical integrabilities established before
subtracting. Its extended majorant alone is not a finite comparison,
contraction, iteration, convergence or uniqueness theorem.

The source-faithful frontier remains actual everywhere spatial
differentiability of the SAME q. The static derivative helper exposes
its hypotheses honestly; C276's totalized numeric gradient bound and
Rademacher do not discharge them. Genuine iterates plus locally uniform
derivative convergence would admit the available derivative-limit
theorem without initial derivative continuity, but those analytic
premises and SAME-q identification still need proofs.

## C278: same-class uniqueness without exceptional-point overclaim

The true two-density collision difference now has a weighted and dyadic
physical comparison with exact four-term coefficient and full sphere.
Both actual mild time integrabilities precede Duhamel subtraction.
Actual local time lower semicontinuity precedes the sum/integral
interchange; finite individual ordinary density norms imply finite
difference norm before its real conversion and true half-kernel L1.

The zero-initial actual Volterra comparison proves EVERY-point equality
of two mild solutions in the explicitly specified finite Bol/Gaussian
class. C357 derives that class from the original source for each
specified representative, then gives an original-input-only theorem:
EACH admitted time and EVERY fixed velocity have spatial-AE equality
of the two original interval-classical solutions. The original
exceptional values are not asserted equal. Literal covering is still
explicit. This is not a general weak/classical solution-class bridge.

This closes the available comparison/uniqueness dependency, not the
existence of a differentiable iteration or limit. Current q still lacks
everywhere spatial derivative witnesses. Future iterates must retain
positivity or prove an exact signed-to-physical collision bridge;
arbitrary signed Picard values cannot be clipped to ENNReal silently.
Derivative convergence cannot assume continuous initial derivatives.
A future limit must derive the finite ordinary norm and other actual
comparison-class hypotheses before this uniqueness theorem applies.
The original beta, initial predicate and full (A.5) target are unchanged.

## C279: actual positive representation, not yet a differentiable iteration

The independent gain and frequency derivative theorems retain the exact
2*A*B and B Gaussian envelopes under EXPLICIT genuine spatial derivative
hypotheses. They derive joint derivative measurability without derivative
continuity. Actual value and derivative L1 precede physical real conversion
and parameterized differentiation; the full unnormalized sphere is unchanged.

The scalar formula now uses literal attenuation from s to t. Its exact
integrating-factor bridge, positivity, initial value, time integrability,
closed-interval ODE and uniqueness are proved, including T=0. Actual gain
and frequency continuity is then derived separately for the existing
specified mild density, and its exact attenuation/ofReal identity is
proved with the SAME initial datum and physical certificates. No signed
iterate is clipped and no coefficient continuity is added as a premise.

This closes the separate static derivatives and existing-solution
representation dependencies proposed after C278. It does NOT give the
current q everywhere spatial derivatives or construct any iteration.
Next differentiate the parameterized scalar expression from true
coefficient derivatives and genuine time-L1 envelopes; then prove a
positive iteration invariant and coupled derivative convergence using
ONE weight reserve. A future limit still needs an actual finite ordinary
Bol norm and mild identity before C278 uniqueness can identify it with q.
No C1 strengthening of the original initial predicate is permitted.
Full (A.5), literal covering scope and Theorem-1 convergence stay open.

## C280: an actual differentiable positive step is not an invariant iteration

The literal scalar derivative and four-term stability comparison are now
proved with genuine integrability before parameter differentiation or
subtraction. The exact s-to-t frequency tail is retained, not replaced by
a different coefficient. Separate physical gain/frequency derivatives and
measurable parameter integrals instantiate the scalar theorem.

The constructed step uses FINAL physical point z, initial point
freeTransport(-t)z and all coefficients at freeTransport(s-t)z. Positivity
precedes ofReal packaging and its exact inverse. Actual mild solutions
are proved fixed points. Under explicit genuine density derivatives and
Gaussian bounds at admitted times, both representations have the same
true spatial derivative. Joint measurability of the output is also proved.
No derivative continuity or velocity continuity is needed.

These results do not supply current q's missing everywhere derivatives.
Nor do packaging finiteness or mere integral measurability establish the
physical coefficient integrability needed by a solution. Next derive
quantitative value and derivative bounds along ONE decreasing weight
schedule, retaining the duration of the actual derivative tail. A new
fixed reserve per iterate and an unsupported L1-times-L1 argument are
invalid. Finite ordinary-Bol bounds need independent spatial control;
Gaussian pointwise caps alone are insufficient. Coupled Cauchy estimates,
the actual limit identity, identification with q and full (A.5) remain open.

## C281: same-schedule value closure is proved, not derivative closure

The physical positive step now has the explicit weighted bound
A0+A^2*F(t). Genuine physical coefficient finiteness and time L1 precede
the comparison; the schedule needs no measurability or continuity premise.
Exact full-sphere kernel moments and their time integrals retain all
coefficients and the zero-time endpoint. The fixed b/2 moment coefficient
is not an iteration weight or a reserve spent again.

From a strict amplitude margin A0<A and beta0>b>0, one positive time
is selected uniformly BEFORE every input family. The linear schedule
beta0-c*s stays above b, and the actual step preserves its pointwise cap,
joint measurability and exact initial value. This is a genuine proved
implication, not an inserted assumption of value-invariance.

No sequence, derivative invariant, contraction or differentiable limit
is constructed by this checkpoint. Ordinary-Bol finiteness requires
independent spatial control. The derivative and contraction coefficient
Theta=A0*I+2*A*F+A^2*P remains a proposed target, despite the proved
I/F/P kernel estimates. The actual s-to-t duration must survive before
bounding its product with gain. Current q's everywhere derivative,
the general source-class bridge, full (A.5) and Theorem 1 remain open.

## C282: actual derivative and stability estimates, without false regularity

The exact one-schedule coefficient Theta=A0*I+2*A*F+A^2*P now bounds
both the genuine physical output derivative (B0+B*Theta) and the
same-initial output weighted difference (Delta*Theta). Actual collision
and time integrability precede these estimates, and the s-to-t tail
length is retained. No regularity of beta or velocity is assumed.

Characteristic continuity follows from genuine coefficient L1 through
the bounded continuous integrating factor, not coefficient continuity.
Actual natural iterates now have one uniform Gaussian VALUE cap and
exact initial data at every index. The canonical derivative extension
is literally fderiv only on the admitted interval and zero outside;
measurability uses true differentiability on the interval subtype first.

None of this proves the current q everywhere differentiable. Common-time
selection, true all-index derivative invariance, coupled Cauchy estimates,
ordinary-Bol control and an actual differentiable mild limit remain the
next dependencies. C380/C381 prototypes are outside this source freeze.
Full (A.5), general source-class equivalence and Theorem 1 remain open.

## C283: a genuine density limit is not yet a differentiable solution

The actual positive iterates now have a uniform genuine spatial derivative
invariant under genuine initial derivative data, without C1 strengthening.
Separately, actual physical stability gives geometric density differences,
pointwise Cauchy, and a measurable finite nonnegative density limit with
exact initial data and the same Gaussian cap. The real limit's joint
measurability follows from actual all-point convergence of the masked
measurable iterates; no arbitrary selected function is declared measurable.

Different existential horizons are not identified. Future joint consumers
must restrict to a common interval and retain the SAME density there.
The uniform derivative bounds do not alone pass genuine differentiability
to the limit. Separate derivative-integral comparisons have the exact
gain coefficient 2*A*Gamma+2*B*Delta and frequency coefficient Gamma,
after actual individual integrabilities, with the original full sphere.

The weighted limit error, physical fixed point, derivative convergence,
actual limit mild equation and ordinary-Bol control remain separate.
C385--C388 are next-cycle ignored work, not this production source freeze.
The newly constructed limit has not been identified with the old q.
Full (A.5), general source equivalence and Theorem 1 remain open.

## C284: the actual limit is a physical fixed point, not yet a classical solution

The real geometric tail theorem and actual iterate convergence now give
the SAME density's weighted uniform rate on an explicitly common horizon.
Actual physical stability, the literal successor formula and this rate
force the fixed-point error to vanish at every admitted point. Both ENN
values are finite before equality. No collision/time integral is commuted
with a limit, and no desired contraction or fixed point is assumed.

The derivative-formula comparison retains Q0=t^2*psi(0)*K^2 and
Q3=integral (t-s)^2*psi*K^3. Genuine individual and outer time L1 precede
subtraction. Separate physical moment bounds control these retained
durations with one half-split time Gaussian, not repeated weight loss.
The scalar comparison still needs its actual physical instantiation.

True derivative convergence, actual limit mild equation, finite ordinary
Bol norm and identification with the earlier solution remain separate.
Every-characteristic continuity and physical derivative-step stability
are next-cycle ignored work. Full (A.5) and Theorem 1 are not claimed.

## C285: actual regularity and derivative stability still precede a derivative limit

The SAME actual Gaussian fixed point now has every-characteristic
continuity and spatial Lipschitz bounds, and hence joint time-position
continuity at every fixed velocity. The common horizon is a genuine
minimum chosen before initial data; the global density is not remasked
and its old zero-outside horizon is recorded separately. No velocity
regularity or derivative of the limit is inferred from Lipschitz control.

Actual same-initial physical steps have genuine output derivatives with
weighted difference Gamma*Theta+Delta*Psi. All actual individual time L1
and derivative representatives precede comparison; Q0/Q3 and 4*A*B*P
remain. A pre-data numerical horizon controls Psi, and the scalar forced
envelope retains density-error forcing. The actual coupled derivative
induction is a separate C396 task, not part of this production freeze.

The exact Mathlib uniform-derivative-limit API requires actual uniform
derivative convergence and actual value convergence; it does not require
continuous derivatives. Those hypotheses must be proved before using it.
Actual collision coefficient continuity, limit mild identity, ordinary
Bol control, C278 identification and full-horizon restart remain distinct.
No full (A.5), general source equivalence or Theorem 1 is claimed.

## C286: actual derivative convergence and the reverse physical equation

The density-error forcing survives the actual derivative induction.
A jointly measurable actual CLM limit has a proved uniform spatial tail;
the exact uniform-derivative theorem gives genuine every-point derivatives
of the SAME constructed density, without derivative continuity. Common
horizons precede data, and the two global fields retain their distinct
larger zero-extension horizons.

The reverse physical fixed-point bridge now derives the characteristic
equation and its real-L1 mild consequence. Individual collision integrals
are finite before real identities, and actual time integrability precedes
FTC. Initial finiteness remains explicit and follows from the initial cap.
No arbitrary weak-solution convention is equated with this classical one.

Uniform finite ordinary Bol control, old/new solution identification,
full-horizon restart and full (A.5) remain separate. C401's weighted-vacuum
route and C402's same-witness constructor are outside this freeze.
No Proposition 7.2, Proposition 3.25 or Theorem 1 is claimed.

## C287: an actual local solution with uniform ordinary Bol control

The SAME constructed q now has actual classical and mild records, genuine
spatial derivatives, and a proved uniform finite ordinary Bol norm.
Comparison with an actual vacuum solution gives the weighted Volterra
inequality. Finite positive-scale preliminary sums follow from the
pointwise Gaussian cap; the final scalar bound is independent of that
scale and its preliminary bound. Exact scale removal recovers norm (1.15)
without an extra Gaussian reserve or assumed evolving norm finiteness.

The constructor keeps its full q/D tuple and pre-data horizon. The norm
consumer adds explicit literal lattice covering and initial ordinary norm
finiteness, not an extra initial derivative assumption. It does not yet
identify this solution with a previously admitted solution.

Gradient-cell time measurability needs a new argument: q differentiable
does not make D continuous. The next exact routes are a true derivative
Duhamel identity and a closed-ball derivative/secant equality including
boundary points. Neither is included in this freeze. No full (A.5),
full-horizon restart or Theorem 1 is claimed.

## C288: genuine derivative identity and the ordinary gradient bound

The literal four-term physical derivative integral now has genuine time
L1 and a SAME-q/D Duhamel identity. Product/scalar/CLM integrability precedes
every analytic identity; derivative continuity is not assumed.

The faster ordinary gradient-norm route uses actual spatial increments:
the finite ordinary DENSITY norm gives finite preliminary increment
bounds, true time measurability and half-kernel L1. Actual Volterra then
propagates the ORIGINAL initial modulus with a coefficient independent
of the preliminary density bound and the shift. Exact coordinate
normalization and closed-cell Fatou give the gradient bound with an
explicit dimension factor. With genuine every-point D, the Riesz and
pointwise norm identities give actual gradient interpretation everywhere.

The separate closed-ball derivative/secant equality genuinely includes
boundary points without C1; it is not needed for this increment route.
The next source constructor must apply the new gradient theorem to its
same q/D, and the generic density premise must be discharged by C401
before a joint estimate is claimed without it. C408/C409 are outside
this freeze. General source/weight equivalence, full-horizon restart,
full (A.5) and Theorem 1 remain open.


## C289: source-initial construction and finite joint norm

The original classical JOINT initial inequality gives both initial
Gaussian caps through the literal covering cell, with finiteness before
real derivative conversion. Numerical margins and T precede f0.
The complete actual constructor witness is preserved, and its proved
density norm supplies the same-witness gradient theorem.

For a supplied actual pointwise Gaussian mild density with genuine D,
initial norm monotonicity and C401 now derive the evolved density bound.
C407 and exact finite-product normalization give a joint coefficient
linear in ofReal Bsrc, keeping weighted Kw and unweighted Ku distinct.
This is actual dependency removal, not a new evolving-norm assumption.
The literal coverage/classical-initial convention and pointwise-versus-
essential solution boundary remain visible. No arbitrary-horizon or
general (A.5)/Theorem 1 closure is inferred.

## C290: exact local comparison and normalized slices

Actual mass conservation and the same-q joint estimate now produce
normalized time slices pointwise equal to q t. The new initial predicate
uses half the current weight, so its doubled weight is exactly unchanged;
its joint real bound is reconstructed only after extended finiteness.

The existing original-source uniqueness theorem, not a new L1 assumption,
closes local comparison at auxiliary betaCmp=b/2. Both source initial
summands descend to weight b. The original phase-essential bound remains
phase-essential; only q's actual pointwise Gaussian bound supplies its ESS
bound in the valid direction. Exact same-density interval restriction
preserves physical characteristic values and endpoints.

The result is each-time/every-velocity spatial-AE equality, not equality
at exceptional original positions or ordinary-supremum/derivative
transport. The auxiliary comparison weight changes no actual solution,
construction schedule or previously proved target norm. Normalized
slice data alone are not a continuation theorem.

## C291: genuine regularity without spending the target weight

This closes a previously explicit classical-representative gap in the
Theorem-1/Appendix-A chain (printed pages 5--7 and 188--189), not a new
interpretation of the unrestricted source solution convention.

The already proved SAME-q numeric joint bound at ORIGINAL beta is used
only to package slices whose genuine differentiability is KNOWN. A fixed
local horizon is selected before the slice or solution data, at initial
parameter beta/2. The comparison solutions have a decreasing schedule,
but no endpoint estimate is recycled to set the next weight: every restart
uses the unchanged original-beta global bound of the SAME density.

Exact classical time translation and local uniqueness give spatial-AE
equality for each time and velocity. Both compared spatial functions are
continuous, so their full pointwise equality is proved BEFORE derivative
transfer. Finite-grid induction, not an unproved limit-closure principle,
covers the entire supplied closed interval. The original noncontinuous
density's exceptional values remain untouched.

The existing canonical time-joint field, not a newly chosen gradient,
is identified pointwise from those genuine derivatives on the exact
closed-time subtype. Riesz and norm bridges are exact. A source-facing
consumer retains the entire previously constructed witness tuple and
derives the fixed finite bound from original assumptions, so evolving
gradient regularity or norms are not introduced as source hypotheses.

General time-weight (A.5), weak/classical equivalence, external-flow
existence, weighted (5.88), main estimates and Theorem 1 remain separate.
The explicit literal lattice cover is retained; no dimensional extension
or ESS-to-pointwise norm transfer is inferred.

## C292: source-exact regular-representative reduction

Theorem 1, printed pages 5--7, compares the literal tensor product times
the same nonoverlap indicator in phase L1. Genuine measurable Fubini and
the actual position/velocity swap turn the constructed representative's
every-velocity spatial-AE equality into phase-AE equality. Actual finite-
Pi null pullbacks then preserve the tensor, its error integrals and both
finite-density guards, including the zero-particle tensor.

The original ESS assumption transfers at exactly weight 2*beta, not by
using the weaker pointwise Gaussian cap. Together with the previously
proved genuine full-horizon regularity, this yields an exact iff for the
repaired target: one may restrict its quantitative test class to genuine
spatially differentiable representatives with a finite uniform original-
beta joint Bol bound. The epsilon threshold remains before f0 and f, and
ONE q is chosen before epsilon, the flow witness, particle count and time.
No initial law, flow, factorial, indicator, rate or target is changed.

The literal cover is an explicit hypothesis of the equivalence, not a
change of the all-dimensional target. The restricted estimate itself is
unproved. General solution conventions, arbitrary-time-weight A.5,
physical contexts/weighted expansions, main estimates and convergence
remain separate. No original exceptional value or ordinary Bol norm is
identified through AE equality.

## C293: actual finite input covariance, with retained boundary choices

Definitions 3.22--3.23, printed pages 32--34, distinguish the finite Q
factor from the signed/unsigned transport and the nonroot integral.
The new proofs act on the literal factor in (3.13), using an actual
MoleculeDataIso rather than assuming weight compatibility.

Unordered linked bottom ends determine exactly the same distances under
compatible charts. The full link product uses the actual link bijection.
The overlap of the printed nonstrict branches at distance epsilon is
handled by transporting each selected convention along the inverse
bijection, not by identifying arbitrary admissible factors.

Both literal line times and full free-flight phase points are preserved,
then the product over ALL lines is genuinely reindexed, including empty
or atom-free lines. Multiplication proves Q covariance; abs congruence
proves the input |Q|, not a signed/unsigned operator identity.

The actual marked decoder constructed from cut data supplies the concrete
isomorphism. Positive lowest layer follows from the selected piece, and
canonical charts satisfy the existing compatibility theorem. No physical
label kernel or supplied weight equality is needed for this finite input.
Definitions 3.1--3.3 and 8.1(3), printed pages 25--27 and 67--68, require
retaining fixed marks here; an ordinary cut is not silently identified
with the source. Figure 11 and (5.87)--(5.94), pages 57--59, are unchanged.

Supported prescribed-flow composition, both convergence certificates,
global input/measure decomposition and weighted source-class multiplicity
remain separate obligations. No termwise claim is inferred from (5.88).
This cycle changes no paper definition, rate, normalization or target.

## C294: source-only convergence under actual trajectory conjugacy

Definitions 3.8 and 3.22--3.23, printed pages 28--34, distinguish actual
reduction support, noninjective preimage sums and nonroot integrals.
The new bridge preserves these layers. Full reduction certificates
transport both ways, deriving the indicator identity, not assuming it.
Actual layer bounds retain the same associated duration and every raw
preimage; source INPUT-SPECIFIC convergence transfers by its genuine
fiber equivalence. No universal raw summability is manufactured.

For two specified all-point/all-time conjugate flows, literal supported
unsigned operators agree before the actual overlap parity gives signed
agreement. A single target convergence record is then constructed from
the source's two summabilities and two separate nonroot L1 certificates.
Actual stored flow charts, root/nonroot assembly and product Lebesgue
measure preservation identify each slice. The exact epsilon factor and
change of variables give signed and unsigned integrals independently.

The literal-Q consumer uses the previously proved function equality
with identical fA, tau, epsilon and inverse-link boundary transport.
It carries target convergence and both actual integral statements to
the printed inputs. Unsigned remains unsignedTransport(|Q|), not an
absolute value applied to the signed answer. No fallback signed sum or
Bochner integral is justified solely by an aggregate identity.

The explicit trajectory conjugacy and source convergence remain real
inputs. Constructing modified-dynamics certificates under compatible
gates and identifying independently selected flows requires further
prescription/uniqueness work. AE uniqueness at some other gate/domain
is not all-point prescribed-flow uniqueness. Relabeling does not prove
the separate supported shear/lifespan composition (5.92)--(5.94).
No weighted (5.88), quotient descent, rate or paper target is changed.

## C295: from actual modified certificates to associated integrals

Definition 3.15(2) and Remark 3.16 require the exact collision iff and
POINTWISE free-flight derivative, not merely an interval-affine surrogate.
Inverse particle reindexing now constructs the complete target certificate:
target full-axis admissibility, initial value and both dynamical conditions
follow from source data and actual admissible-prefix gate compatibility.
Existing uniqueness at the SAME target gate/input is then sufficient
to compare the constructed and separately selected target trajectories.
It remains an explicit premise, not a consequence of certificate extensionality.

Definition 3.17's finite gate has a separate exact transport proof:
actual Parent paths preserve the proper-descendant set with self erased;
remaining C-atoms, all completed descendants and unordered pair incidence
are preserved through the actual atom/line maps and compatible labels.
OutsideAmbient stays false. Mapping an explicit completed view is not
identifying two independently selected oracle reductions or layer indices.

For two actual specified flows, the derived trajectory conjugacy now
feeds the literal associated-integral consumer. Its same source convergence,
stored charts, tau/epsilon/fA, inverse-link boundary and nonroot measure
yield target convergence BEFORE both integral equalities at every root.
No desired trajectory, support, operator or integral equality is assumed.

The paper's AE qualifications are not silently strengthened: all-input
target well-definedness is plainly a residual premise of this pointwise
route. Variable-terminal reduction transport, real history-local oracle
compatibility and supported shear composition still need actual proofs.
No weighted (5.88), Proposition 3.25, 7.2 or Theorem 1 is asserted.

## C296: final shear and exact variable-terminal reduction transport

Printed pages 57--59, especially (5.93) and Footnote 9, prescribe
REAL positive-part final displacement. C440 retains the sentinel
ellHi+1 and proves root displacement zero. Actual coordinate assembly
reduces T2 to the nonroot measurable equivalence, whose phase-wise
volume preservation lifts to the genuine product measure. A separate
L1 iff accompanies the real integral identity; no default-zero integral
argument establishes a convergence hypothesis.

Printed pages 28--34, especially Definition 3.8 and Footnote 6, require
a different terminal convention from Definition 3.22's fixed duration.
C442 preserves the whole closed terminal band and actual last endpoint.
It transports every structural/event/side/ownership field, including
the zero-layer case, but assumes real all-time trajectory conjugacy.
Full reduction covariance does not establish closed-history locality,
independence from outgoing germs, oracle equality or layer selection.

The final-shear measure effect is now proved. Initial T1 still needs
its literal Q/link bridge; true source well-formedness already says
linked endpoints start at one. Supported flow composition and the
weighted source-class/multiplicity identity (5.88) remain separate.
No Proposition 3.25, 7.2 or Theorem 1 conclusion is asserted.

## C297: Fable integration, source scope and quantitative frontier

The PDF review of printed pages 14, 25--34, 62--64 and 96--98 affected
integration in two substantive ways. First, preserve the reflexive equality
case in the original-layer Definition-3.19 connection characterization:
an occurring atom-free line still has a singleton exact owner. Second, do
not describe the natural-cap candidate as the literal Proposition 7.2.

Definition 1.6 fixes the permitted dependencies of ordinary C, fixes Gamma(d),
and requires sufficiently small epsilon after the relevant Cstar choices.
The submitted candidate instead asks for C uniform even in dimension and
places Cstar before arbitrary parameter records. Its unchanged proposition
is now labelled NaturalCapUniformCounting and remains unproved.

Equation (1.32) is a real recurrence. The implemented terminal natural cap
is floor(abs(log epsilon)); raising that floor need not give the same
integer thresholds as raising the real scale. The logarithmic proof's
upper comparisons are valid, but a bound on its natural-cap F class is
not automatically a bound on every paper F molecule. A complete exact
carrier/scale bridge or a real-cap generalization is still necessary;
terminal floor equivalence alone is insufficient.

The production invariance proof retains the full raw incidence, actual
bond identities, inside-set component quotients, all layer crossings and
initial-linked particles. Its source has 35 public exports, not the
32 printed by Fable's old audit. All 35, including three public simp
helpers, are now covered by the fresh 78-declaration integration audit.

Five proof bodies and their mathematical quantifiers are preserved modulo
the approved public-symbol/import renames. Corrections are to scope and
audit coverage, not an unannounced weakening of mathematical statements.
The external handoff gained Section 4D during integration; that route note
is not a new code delivery. Keep legacy and corrected F carriers distinct.

For quantitative counting, full molecule information must survive the
encoding. Counting supplied plane trees alone does not count molecules.
The extra-bond choice on printed page 63 carries the m^(2R) scale, not
m^R. Adjacent-layer subset choices require a proved bridge to actual
matching data; any additional bijection choices must be counted or
proved redundant under the exact isomorphism relation. Reuse C249 for
initial-set/forest choices. None of this is yet the full Proposition 7.2.

## C298: initial input action and actual admissible histories

Complete printed pages 28--34 and 57--59, including Figures 5--9 and 11
and Footnotes 6 and 9, were freshly read and visually checked. The source
review keeps the R1-inverse action straight: because R1 f is f composed
with T1-inverse, the page-59 input action is composition with FORWARD T1.
C443 proves exactly that action and the equivalent inverse-input identity.

The real (startLayer-1)*tau agrees with the nonnegative input time only
on the stated positive-lowest-layer domain. The Q spatial shift uses
(startLayer-ellLo)*tau, so its literal T1 simplification retains ellLo=1.
Actual well-formedness already forces linked endpoints to start at one.
It preserves the SAME explicit per-link boundary convention, including
the overlapping distance=epsilon boundary, not arbitrary witness records.

Root finish sentinels make FINAL T2 vanish on roots. They do not force
root START layers to be one. Initial T1 fiber covariance must therefore
transform root variables as well; the separate C445 task keeps this data.

C444 is an equivalence of actual admissible histories, not only their
unconstrained function carriers. Reindexing a genuine full admissible
extension proves the target property, while the map's returned data is
independent of which extension witnesses admissibility. This does not
prove that prescribed reductions or terminal outgoing germs are determined
by the closed prefix, and does not discharge an arbitrary selected oracle.
The source flow-composition and weighted (5.88) arguments remain open.
