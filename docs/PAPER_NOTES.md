# Paper correspondence and interpretation notes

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
