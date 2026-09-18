# C547: Noncompact sharp-domain lower bounds in the actual cut formula

Base: verified and pushed C546 `a88a53cddb6beb2d09840330d8d2ffc3d635eea2`.
Four additive modules, 399 source lines, 11 public declarations
(one definition and ten theorems), one excluded private chart helper.
All 3650 prior production sources remain unchanged.

## Locked paper and exact interpretation

Locked arXiv:2408.07818v3 SHA256:
`61cc39d44eabf2f119880a9f1bd0cbb9409382ac3f67beff4c952f69290a30ed`.
Complete printed pages 64--73 were reread in this cycle. Page 73 was also
rendered and visually inspected. This includes Definition 7.3, the entire
Proposition 7.5 proof and Remarks 7.4--7.7, Definitions 8.1--8.12,
Propositions 8.13--8.14 and Remark 8.15. The paper's original variables,
whole strict time domain, printed flux and ordered cut interpretation
remain mathematical authority.

Remark 8.15 describes replacing Dirac factors by approximations of
identity and taking an appropriate distributional limit. The present
result removes a compact-test restriction from ONE SIDE of the existing
regular approximation. It is not the unrestricted distributional identity.
The general O-segment equality (8.5)--(8.6) and the actual phase-assignment
bridge are a separate next dependency; equal support alone will not be
accepted as equality of those measures or their normalizations.

## Proved removal of compact support

The radial cutoffs max(0,min(1,n+1-norm x)) are defined on the ORIGINAL
star-edge phase and real atom-time carrier. Their continuity, range [0,1],
monotonicity, pointwise eventual equality to one and compact support in
the original closed ball are proved. Empty carriers and zero spatial
dimension are allowed in these exhaustion facts. No auxiliary output
carrier, removed bottom variable or altered Haar measure is introduced.

Multiplying any continuous original Q by each cutoff gives an actual
continuous compact test. For ANY measure on the same carrier, monotone
convergence of the original sharp-domain lower integrals recovers the
whole lower integral of a measurable nonnegative Q, including infinity.
The original domain is never replaced by a product of cut-output domains.

For the EXISTING regular source measure, each compact cutoff test's L1
is derived before restriction to the measurable original domain and
before conversion from its real integral to its lower integral.
No finiteness or integrability premise on the uncut Q remains.

C546 applies to each compact cutoff test. Since cutoff*Q <= Q, the same
ordinary canonical profile integral is ordered at every scale. Monotonicity
of ENNReal liminf gives one common upper bound for the entire exhaustion;
its monotone limit proves the noncompact sharp-D lower/liminf inequality.
This retains potentially infinite values on BOTH sides, rather than
relying on a default real integral for a nonintegrable function.

The actual cut consumer uses the original same-Q ordinary lower-integral
formula, valid also for infinite values. It preserves free-outer/fixed-inner
integration, WHOLE original D through the genuine inverse chart, and the
actual outer-dependent fixed-copy phases. The full-source gluing identity
is proved, not assumed. Noncompactness adds no measurability premise beyond
the retained continuity of Q.

## Frozen declarations

The [four-source manifest](NONCOMPACT_SHARP_DOMAIN_C547_SHA256.txt) freezes
11 public declarations exactly once in each registry. Private fullGlue is
excluded.

- `Boltzmann.Molecule.definition73RealAssociatedCompactCutoff`
- `Boltzmann.Molecule.continuous_definition73RealAssociatedCompactCutoff`
- `Boltzmann.Molecule.definition73RealAssociatedCompactCutoff_mem_Icc`
- `Boltzmann.Molecule.monotone_definition73RealAssociatedCompactCutoff`
- `Boltzmann.Molecule.tendsto_definition73RealAssociatedCompactCutoff`
- `Boltzmann.Molecule.hasCompactSupport_definition73RealAssociatedCompactCutoff`
- `Boltzmann.Molecule.continuous_hasCompactSupport_definition73RealAssociatedCompactCutoff_test`
- `Boltzmann.Molecule.tendsto_lintegral_definition73CompactCutoff_wholeDomain`
- `Boltzmann.Molecule.ofReal_integral_definition73CompactCutoff_wholeDomain`
- `Boltzmann.Molecule.lintegral_definition73WholeRealDomain_le_liminf_canonical`
- `Boltzmann.Molecule.MoleculeData.lintegral_wholeDomain_le_liminf_toyCut_canonical_of_full`

## Scope retained, not concealed

The main bound is UNNORMALIZED, for a FULL source, positive dimension and
epsilon, and continuous NONNEGATIVE real Q. No compactness, L1 or finite
integral premise remains on Q. Earlier results' epsilon normalizations
are untouched. This is still one-sided: no upper bound, sharp-D convergence,
limit exchange, arbitrary fixed-end singular composition, general O-surgery,
discontinuous physical-test equivalence, unrestricted Delta, Proposition
7.5/8.14, Sections 1--8 or Theorem 1 closure is asserted.
Alexander/BFK/first-band and the externally owned Sections 12--15 work
remain with their owners.

## Verification

All FOUR ignored prototypes ACTUALLY passed strict checks:
original-carrier exhaustion session58027 in17.177s; monotone integral,
noncompact estimate and actual cut consumer session7197 in14.937s,
15.707s and16.547s. Successful logs are empty. Earlier scratch failures
were shifted-order elaboration, eventual-equality syntax and one
Function.comp beta reduction; no mathematical statement or gate was
weakened to repair them.

Every successful command used trust=0, warningAsError=true and
autoImplicit=false. Root reviewed the paper context and exact carrier,
L1/conversion, monotone-infinity, liminf direction and dependent cut
parameters. Independent read-only review of all four production sources
and the directly consumed statements PASSED, with no actionable issue.
It checked the original carrier and measure, infinite-value monotone
limit, derived L1 before conversion, liminf direction, full gluing and
actual dependent cut parameters. This is source review, not a separate
compiler run.

Production build and all six actual-path strict checks ACTUALLY passed,
session82449 exit0: build84.919s and strict batch114.151s. The four source
checks took14.161s,13.827s,14.125s,14.615s; umbrella16.671s and audit38.118s.
Source and umbrella logs are empty. All eleven new public declarations
use only standard Lean axioms. Exact registration, private exclusion,
command/log hashes, environment receipts, frozen sources and preservation
of all prior production sources passed root QA.
Strict index tree: `35feac361d2cca9e7b7d6f22327a13eeb648c1ee`.
Manifest SHA256:
`09bfbf06c0a8f5f6d763fc9d06a4682e377242b165badf4317ec7f5f8e5b620a`.
Parent receipts SHA256:
`bdfce20aea8ebe5cf5a1e8b021a9e8b943ec9e0177e424366ab939f1ca5e11cb`.
Strict receipts SHA256:
`aed39a353ce8a36f00ac0ef510027dcbc56cb668e35186515d0b60479e583037`.
Environment SHA256:
`35be3d80fd44b6c5e73b98dc847f203b5680bddd8c6a077d69cbb7d5bdacdc14`.
Audit log SHA256:
`30131cb1cbea630daa5945de91c6c697f4ee27cc0df397d7864b5a2e4973c871`.
Final unchanged full gates remain required before checkpoint.
Counts: 3654 imports, 24574 blueprint names and 22421 audit names.
The existing absent Examples target is an explicit skip, not a compiled target.

C546 final fullverify20481 ACTUALLY exited0 in94.867s, full logSHA256
`63008df1649af29decb9820ddba01b518f81f7a1ebb8b674b1275e4b98987761`,
receiptsSHA256
`c7159f1b6c2e5747787e4eee6fa9f8a18e89e0bf94f05a12df8917f3318121ff`.
Safe mainFF and sairmath push plus exact remote readback8168 ACTUALLY
exited0. Protected main PARALLEL_WORK_SPLIT hash remains
`70cb189f3580945414c8610708f89dafda7471b731998423048734b77451effe`.
