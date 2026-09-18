# C545: Concrete normalized profiles and strict-domain ordered cut limits

Base: verified and pushed C544 `f3c8c8d6d2714c56fb87b041bae08dbb7c9739e3`.
Four additive modules, 422 source lines, 16 public declarations
(two definitions and 14 theorems), one excluded private bump helper.
All 3643 preceding production sources remain unchanged.

## Locked source and exact scope

arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages 64--73 were read: Definition 7.3 residuals, flux,
whole strict domain and epsilon normalization in (7.3)--(7.6);
Definition 8.3(1), Definition 8.12(2), Proposition 8.14 (8.3)--(8.4)
and Remark 8.15. The C-only cut interpretation is unchanged.
This checkpoint proves an explicit TWO-stage regular approximation,
not the general O-segment surgery or the unrestricted singular operator.

## Proved dependency removal

A concrete compact smooth bump with inner radius one and outer radius two
is normalized in the ORIGINAL full local residual Lebesgue volume.
Its nonnegativity, continuity, compact support, exact support ball,
unit integral and positive-scale unit integral are all proved.
Normalization uses positivity and finiteness of the actual bump integral;
it is not an uninhabited profile package or a renamed unit-mass hypothesis.
The dilation uses the full local residual dimension, including the scalar
radius residual. Every natural spatial dimension is admitted by these
profile theorems.

The actual ordered cut limit now has NO local-profile existence,
compactness, measurability or normalization premise: it uses that concrete
profile at each original atom. The two OUTPUTS' original integer epsilon
factors occur in their actual free-outer/fixed-inner positions.
Their proved product identity, valid at the inherited positive epsilon,
gives the UNCHANGED original regular associated functional as limit.
No epsilon exponent is rounded, dropped or replaced by a count heuristic.

The ORIGINAL strict real time domain D is already proved open.
One minus a thickened indicator of its complement constructs continuous
inner cutoffs. Each is between zero and one and zero everywhere outside D;
they converge pointwise to its exact indicator, including ON the boundary.
All original real layer inequalities, parent inequalities and signed clocks
remain. No total chronological sector or product of output domains replaces D.
No ambient or singular boundary-nullity premise is added.

Multiplying the SAME original compact continuous signed Q by these cutoffs
preserves continuity and compact support. Its original regular-source L1
is derived by the existing compact-test theorem. The actual norm bound and
pointwise limit then give dominated convergence to the exact integral of
1_D Q in the SAME regular measure, for every real epsilon and dimension.

Finally, both limits are connected in a proved existential construction:
for EACH cutoff first send the canonical residual scale to infinity in
the actual normalized free-outer/fixed-inner cut integral; THEN remove
the cutoff. The intermediate limits are explicitly constructed as the
existing regular functional of the cut-off test, not supplied as premises.
The final limit is the original regular functional of the exact 1_D Q.
The same inverse integration chart reads Q and the WHOLE domain; fixed
copies retain their actual outer-dependent parameters.

## Frozen declarations

The [four-source manifest](CANONICAL_CUT_DOMAIN_C545_SHA256.txt) freezes
16 public declarations, exactly once in each registry.
The private localResidualBump helper is excluded.

- `Boltzmann.Molecule.definition73CanonicalLocalResidualProfile`
- `Boltzmann.Molecule.definition73CanonicalLocalResidualProfile_nonneg`
- `Boltzmann.Molecule.continuous_definition73CanonicalLocalResidualProfile`
- `Boltzmann.Molecule.hasCompactSupport_definition73CanonicalLocalResidualProfile`
- `Boltzmann.Molecule.integral_definition73CanonicalLocalResidualProfile`
- `Boltzmann.Molecule.support_definition73CanonicalLocalResidualProfile`
- `Boltzmann.Molecule.integral_definition73CanonicalLocalResidualProfile_scaled`
- `Boltzmann.Molecule.MoleculeData.tendsto_toyCut_canonical_normalized_of_full_compact`
- `Boltzmann.Molecule.definition73WholeRealDomainCutoff`
- `Boltzmann.Molecule.continuous_definition73WholeRealDomainCutoff`
- `Boltzmann.Molecule.definition73WholeRealDomainCutoff_mem_Icc`
- `Boltzmann.Molecule.definition73WholeRealDomainCutoff_eq_zero`
- `Boltzmann.Molecule.tendsto_definition73WholeRealDomainCutoff`
- `Boltzmann.Molecule.continuous_hasCompactSupport_definition73WholeRealDomainCutoff_test`
- `Boltzmann.Molecule.tendsto_integral_definition73WholeRealDomainCutoff_fullRegular`
- `Boltzmann.Molecule.MoleculeData.exists_toyCut_canonical_wholeDomain_iteratedLimit_of_full_compact`

## Verification

All four ignored prototypes ACTUALLY passed their first strict checks:
session96801: canonical profile37.957s, normalized cut19.583s,
whole-domain cutoff21.320s; session10814: two-stage consumer39.052s.
All successful logs are empty. Every check used trust=0,
warningAsError=true and autoImplicit=false. Root reviewed native
normalization, dimensions, both epsilon factors, original strict-domain
identity, domination in the correct singular regular measure and the
order of limits. Delegates remain usage-limited; no independent-agent
review is claimed.

Production build and all six actual-path strict checks ACTUALLY passed,
session1664 exit0: build104.848s, strict batch145.543s. All commands used
trust=0, warningAsError=true and autoImplicit=false. Source and umbrella
logs are empty; all 16 new public declarations use only standard Lean axioms.
Namespace, source hashes, exact registrations, private exclusion, actual
commands/log hashes and preservation of prior sources passed root QA.

Exact production receipts:

- Strict index tree: `25937b4e6746d8b043dc9ba756c39c65b334dfdd`.
- Manifest SHA256: `feabe44cde824a36e9a5c2e1013185b8aa54d074fa821c9afbf96fe923da42dd`.
- Parent receipts: `826bb083b58848d55553ff46398282d1b07deb1342836155fb930b937bf6b3a1`.
- Individual strict receipts: `169f0cf22dedea71903c34a749f8bb9982fd0e1fde8309da50bb36fa27cdd82a`.
- Compiler/environment receipt: `4eedd13828ec2fc42dac2e89464ca9d45cac82df1dc03b4ec9ac6d5a4a14c824`.
- Build log: `b0b254e120fc9b7ac9bad150b00e5472f1d60f0e2d384537b71f76a598246f19`.
- Audit log: `865442ba29db22bf6300e9605190ac3d7a81fea36880b9b0d36fb42c85528a5f`.

Only four receipt documents change after the strict tree. Final unchanged
full gates must pass on the stable intended index before checkpoint.
Expected counts: 3647 imports,
24557 blueprint names and 22404 audited declarations.
The existing absent Examples target is an explicit script skip, not a
compiled target. Checkpoint and authorized push require actual exits.

## Exact residual boundary

The two-stage theorem does NOT exchange the residual and domain-cutoff
limits and does not prove a sharp-D single-scale approximation or diagonal
limit. It does not identify two independently defined fixed-end singular
operators with that limit. The inherited FULL source, positive dimension
and epsilon, compact continuous base Q and actual well-formedness remain.
No discontinuous physical indicator, noncompact literal density, arbitrary
fixed-end singular disintegration, general O-segment surgery, unrestricted
Delta, Proposition 8.14, Sections 1--8 or Theorem 1 closure is claimed.
All new Alexander/BFK, Section 15 and external counting remain external.

C544 actually pushed in session66408 and the exact remote SHA was reread.
Its final35416 exited0 in127.298s; full log SHA256
`510a7ef25bc34fbac815bf640d4f8f7689af4bb05525b455cfbf7d47643ae4b7`.
Protected main PARALLEL_WORK_SPLIT SHA256 remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.
