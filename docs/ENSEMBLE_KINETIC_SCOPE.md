# Grand-canonical and kinetic source scope

Status: equations (1.6)-(1.14) and Section 4.3's equations (4.9)-(4.18) are
frozen at the definition level; the geometric interpretation of equation
(1.15) remains under explicit review.

This note records the exact source conventions used by the statistical and
kinetic modules. The source is arXiv:2408.07818v3, principally printed pages
5-6 and 36-37, in the file `../paper/2408.07818v3.pdf` relative to the
independent project root.

## 1. Grand-canonical sector law

Equation (1.6) assigns sector probability by

```text
P(z^0 = z_N^0 in A subseteq D_N) = (1/N!) integral_A W_0,N(z_N) dz_N.
```

The displayed equation (1.7) has `1/N!` on both sides of its defining
equality. Cancelling that common coefficient gives

```text
W_0,N(z_N)
  = Z^(-1) epsilon^(-(d-1)N)
      product_(j=1)^N f_0(z_j) 1_(D_N)(z_N).
```

Consequently, `W_0,N` itself contains no factorial. The coefficient `1/N!`
belongs to the probability law and to the partition sum. Inserting another
factorial into `W_0,N` would change both equations (1.6) and (1.8).

The exact partition function is

```text
Z = 1 + sum_(N>=1) epsilon^(-(d-1)N) / N!
      * integral product_j f_0(z_j) 1_(D_N)(z_N) dz_N.
```

The leading one is the vacuum sector. The Lean definition therefore uses a
literal leading one plus a sum indexed by `n + 1`, rather than relying on a
later identification of the zero-particle volume.

The initial density is represented on the ambient labeled configuration
space and is zero outside `D_N`. This makes the unrestricted integrations in
equation (1.11) literal. The sector measure applies `1/N!` to the measure with
density `W_0,N`.

The partition function is an extended nonnegative number. Its nonvanishing is
proved from the vacuum term. For `epsilon > 0`, finiteness is now derived from
the normalization of `f_0`: Tonelli's theorem gives unit integral for every
unconstrained finite product, the non-overlap indicator can only decrease a
sector integral, and the resulting terms are dominated by the exponential
series with activity `epsilon^(-(d-1))`. Thus total initial mass one has no
additional partition-function hypothesis.

## 2. Correlation function

Equation (1.11) is encoded exactly as

```text
f_s(t,z_s)
  = epsilon^((d-1)s)
      sum_(n>=0) 1/n!
        * integral W_(s+n)(t, append(z_s,z_n)) dz_n.
```

This is a rescaled grand-canonical factorial correlation. It is not a
fixed-particle-number marginal. There is no additional `s!`, binomial
coefficient, or normalization factor. The append operation retains the first
`s` labels and places the integrated labels in the final `n` coordinates.

### 2.1 Truncated and error correlations

**Source:** Section 4.3 and Definition 4.8, printed pages 36-37, equations
(4.9)-(4.18).

Equation (4.9) first identifies the original final density with E-evolution
of the supported initial density and then writes final E-evolution as `L`
applications of the time-`tau` E-operator. For every positive layer `ell`,
(4.10) partitions configuration space into the truncated and error domains.
Proposition 4.7 gives the domain-restricted E/T comparison used in (4.11),
and (4.12) defines the signed error operator

```text
S_(ell,N)^err(tau)
  = (S_N^E(tau) - S_N^ell(tau)) composed with 1_(E_N^ell).
```

The ordered products in (4.13)-(4.14) put larger layer numbers on the left.
Equation (4.13) telescopes E-evolution into the ordered truncated evolution
plus the propagated error terms; (4.15) selects the terminal layer and (4.16)
names their signed sum.

Definition 4.8 applies the same rescaled grand-canonical tail construction as
(1.11). Equation (4.17) uses the nonnegative truncated sector density at an
arbitrary layer, whereas (4.18) uses the signed final error density. The
factor is exactly `epsilon^(s*(d-1))`, each tail has coefficient `1/n!`, and
the integrated labels occupy the final `n` coordinates.

`HardSphere/TruncatedCorrelation.lean` keeps the two numeric domains
separate. Truncated sector densities and (4.17) use `ENNReal`; conversion to a
real truncated correlation requires an explicit finiteness witness. Error
sector densities and (4.18) are real-valued; every Bochner tail integral and
the resulting series carry explicit integrability and summability evidence.
No sign condition is imposed on the error correlation.

Equation (4.10), the ordered-product identities (4.14)-(4.15), and the finite
telescope are proved. Equation (4.11) is proved conditionally from a supplied
Proposition-4.7 comparison and error-domain integrability. Equations (4.13)
and (4.16) then follow in the signed realization from those per-layer inputs.
Equation (4.9) remains an unproved proposition because its positive O/E and
E-semigroup statements are not supplied by the existing real-valued
Proposition-4.5 interfaces. `Definition48PositiveSignedCompatibility` keeps
the required identification between nonnegative and signed fiber sums as a
separate unproved boundary.

## 3. Boltzmann-Grad scaling statement

The exact convention used by equations (1.7)-(1.8) is the activity

```text
epsilon^(-(d-1)).
```

Equation (1.12) then states informally that

```text
E(N) * epsilon^(d-1) is approximately 1
```

with an error described as `O(epsilon)`. The displayed statement does not
specify the constant, the small-parameter range, uniformity, or parameter
dependencies. The activity is therefore frozen as a definition, while no
unqualified equality or quantitative theorem is attributed to (1.12).

## 4. Collision operator

Equations (1.13)-(1.14) use

```text
integral_(v_1 in R^d) integral_(omega in S^(d-1))
  ((v-v_1) dot omega)_+
  * (f(x,v') f(x,v_1') - f(x,v) f(x,v_1)) d omega d v_1.
```

The frozen conventions are:

- integration over the full unit sphere;
- ordinary unnormalized Euclidean surface measure;
- the positive part `max (((v-v_1) dot omega)) 0`;
- the post-collisional velocities in equation (1.14);
- no factor `1/2`;
- no factor involving `epsilon`.

The implementation first defines nonnegative gain and loss terms by
`lintegral`. A real gain-minus-loss value requires an explicit proof that both
extended integrals are finite. This avoids the unsafe convention in which a
nonintegrable Bochner integral or `ENNReal.toReal` at infinity silently
produces zero.

The paper does not specify whether its assumed solution is classical, strong,
mild, or weak. The final theorem interface must therefore document its chosen
solution predicate and provide separate adapters from stronger notions. It
must not use bare derivative operators that default to zero when the relevant
derivative does not exist.

## 5. Weighted norm review boundary

Equation (1.15) prints

```text
sum_(k in Z^d) sup_(|x-k| <= 1, v in R^d)
  exp(beta |v|^2) |f(x,v)|.
```

The nearby prose describes the spatial localization as unit cubes, while the
display uses the notation `|x-k| <= 1` without naming the norm. Interpreting
the display as Euclidean radius-one balls is not harmless in arbitrary
dimension: those balls centered at `Z^d` do not cover all of `R^d` once the
dimension is sufficiently large. Interpreting it as a cube or sup-norm bound
changes the literal geometry.

Until the proof locations using this norm have been audited, the project will
not silently choose between these readings. Every other frozen feature must
remain unchanged: the lattice index is `Z^d`, the supremum is pointwise rather
than essential, all velocities are included, the weight is
`exp(beta * norm(v)^2)`, and the outer operation is an infinite nonnegative
sum. A parameterized localization interface may be used before the final
geometry bridge is proved.

## 6. Implemented declarations

The current definition-level implementation is split across:

```text
Boltzmann.Statistical.ConfigurationAppend
Boltzmann.Statistical.SymmetricDensity
Boltzmann.Statistical.GrandCanonical
Boltzmann.Statistical.Correlation
Boltzmann.Statistical.HardSphereEvolution
Boltzmann.HardSphere.TruncatedCorrelation
Boltzmann.Kinetic.CollisionOperator
```

Flow transport in equations (1.9)-(1.10) is implemented on the explicit
regular domain, with inverse pullback, ambient zero-extension only as an
almost-everywhere representative, exact pushforward sector laws, and the
external `1/N!` coefficient unchanged. Trajectory uniqueness also proves that
the ambient evolved density is independent almost everywhere of the selected
Alexander certificate and that the resulting sector measure is independent
exactly. The quantitative form of (1.12), the final geometry of (1.15), the
Section-4.3 positive/signed compatibility and analytic boundaries, and a
reviewed Boltzmann solution predicate remain separate obligations.
