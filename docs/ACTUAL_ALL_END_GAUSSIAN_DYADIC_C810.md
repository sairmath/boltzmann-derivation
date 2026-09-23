# C810: actual all-end Gaussian and end-labelled dyadic family

Status: production and receipt QA passed; unchanged final gate and push pending.

Production55504 REAPED actual0: build22.938s /
all4 actual-path strict56.1s,
2 sources plus umbrella and complete35856-declaration audit, threads2/sourcejobs2.
ROOT and independent production receipt QA PASS. Exact production tree
acd64d63ff0e472e6668b2b000923257d50f9750; strict-results SHA256
5954f47e1ddfd699218c7243de9e41503f0e8049cb38ce1ccd5aeb071b408ab8.
Unchanged stable-index final verification and C810 commit/push remain pending.


## Paper step, actual declarations and downstream application

Locked paper printed88--90, (9.68): gamma=beta/6 changes the bottom
coefficient gamma into the all-end gamma/2=beta/12, then into the dyadic
gamma/8=beta/48. The actual source application consumes C809 directly;
it is not a record assuming energy or the resulting integral inequality.

ActualAllEndGaussianAngular.original_real_scale_allEnd_gaussian_angular_domain_bound
invokes ActualGaussianAngularDomain.original_real_scale_gaussian_angular_domain_bound
ONCE with its SAME chosen family, B, V and exact projected T. On the OWN
scheduled source, existing local energy gives top energy=bottom energy.
The actual end union/intersection identity gives
E_allEnds+E_emptyEnds=2 E_bottom, hence E_allEnds<=2 E_bottom.
Isolated empty ends are retained; no false equality is used.

Apply C809 to Qtilde=Q exp(gamma E_bottom-(gamma/2) E_allEnds).
This measurable positive compensation is >=1 on the own source; nonzero
Qtilde implies nonzero Q and preserves every original cutoff. Its angular
RHS cancels POINTWISE at EVERY complete decoded state to the desired
all-end Gaussian. No source-AE statement is transferred to an unweighted
angular measure, no density is divided out, and no continuation is normalized.

ActualEndDyadicGaussian.gaussian_le_tsum_dyadicCutoff proves the scalar
gamma/2 to gamma/8 upper bound. For radius<=1, BOTH n=0 and n=1 terms
are retained, and exp(-gamma/8)+exp(-gamma/2)>=1 for gamma<=1.
For radius>1 the existing least dyadic upper shell is <=2 radius.
ActualEndDyadicGaussian.allEndGaussian_le_prod_dyadicCutoff applies this
to the literal original endEdges subtype, including fixed/empty ends.
ActualEndDyadicGaussian.allEndGaussian_le_tsum_dyadicFamily consumes
that product and the existing finite-Pi nonnegative integral theorem
at count measure, yielding the exact end-labelled family sum.
Empty end carriers and infinite nonnegative sums are included.

## Original hypotheses and precise residuals

- ACTUAL APPLICATION PROVED: C809's complete original real-scale P9.8
  parameter hypotheses, dimension>=2, original gamma range, actual
  cut tree/schedule, one whole-three all-O terminal, other terminals
  elementary OR atom-empty, original P9.9 L threshold and end X>=1.
  Q has the same measurable/global logarithmic speed/end-X/other-terminal
  L^Cv/full-clock cutoffs. No new energy, L1, Q<=1, finite-Q, normalization,
  source-identity or alignment premise is introduced.
- EXACT ACTUAL OUTPUT: the same original Q exp(-2 gamma E_bottom)
  integral is bounded by the full B Q exp(-(gamma/2) E_allEnds) angular
  continuation in V and T; all omitted-clock B bounds, epsilon^(d-1),
  sphere, spectators, anchor, original clocks and both full kernels remain.
- DYADIC INPUT PROVED: positive gamma<=1; arbitrary actual incidence and
  end velocities. Its entire natural family is an upper-bound enlargement,
  not equality with a rounded finite logarithmic cap. No end-count versus
  atom-count substitution or gamma-uniform summability is asserted.
- DOWNSTREAM STILL INTERNAL: inserting the family into the actual integral
  and performing the numerical dyadic sum/sup step, simultaneous multiple
  or mixed-C components, and actual remaining-operator pairing (9.77).
  Different end cutoffs may choose different angular witnesses; they must
  not be silently identified. Full (9.74), P8.18/P6.2/Theorem1 stay open.

C2127's only scratch import is redirected to its already reviewed and
verified C809 production module, whose exact hash and BASE bytes are pinned.
No C809 declaration is duplicated or re-registered. Promotion otherwise
changes only ignored-draft comments/trailing spaces, not mathematical text.
Parallel P12.10 historical-focus/assignment work remains coordinator-owned;
local deliveries are not a global-count proof. Only Alexander/BFK external.

## Exact source and verification inventory

- `Boltzmann/Estimates/ActualAllEndGaussianAngular.lean`: 1 public, 3 private; scratch strict0/9.624s (`tmp/c810-all-end-dyadic-r2/results.json`).
  - `Boltzmann.Molecule.ActualAllEndGaussianAngular.original_real_scale_allEnd_gaussian_angular_domain_bound`
- `Boltzmann/Estimates/ActualEndDyadicGaussian.lean`: 3 public, 0 private; scratch strict0/7.746s (`tmp/c810-end-dyadic-r3/results.json`).
  - `Boltzmann.Molecule.ActualEndDyadicGaussian.gaussian_le_tsum_dyadicCutoff`
  - `Boltzmann.Molecule.ActualEndDyadicGaussian.allEndGaussian_le_prod_dyadicCutoff`
  - `Boltzmann.Molecule.ActualEndDyadicGaussian.allEndGaussian_le_tsum_dyadicFamily`

Public declarations are registered exactly once, private helpers excluded. Failed scratch receipts remain. Default budgets, original definitions and unchanged scripts/verify.sh are preserved. Actual production-path checks and the stable intended-index full gate precede any commit/push.
