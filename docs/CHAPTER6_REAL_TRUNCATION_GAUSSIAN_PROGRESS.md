# Original truncation-source Gaussian and clock estimates

The original real truncation family now supplies a common Gaussian/clock prefactor and its actual scheduled-source version. The exceptional top is retained exactly. Its all-C condition and total rank cap yield the inputs to the existing constructive multilayer proof; no top root or previous-layer clause is added.

## Exact source and reused construction

[RealTruncationGaussianSource](../Boltzmann/Estimates/RealTruncationGaussianSource.lean) proves that an all-C physical layer has an edge-free exact auxiliary cluster multigraph, hence a forest. Original lower-layer forests then give every forest needed by the multilayer construction. At the top, each exact cluster rank is nonnegative and at most their sum, which is bounded by the original induced-layer rank. The original cap gives every cluster rank at most `2 * Gamma`; lower clusters retain their stronger original bound.

[RealTruncationGaussianClock](../Boltzmann/Estimates/RealTruncationGaussianClock.lean) directly calls the existing common-prefactor theorem. Its unused particle and component cap fields are filled by finite maxima on the original carriers; their values do not occur in the conclusion. These are proved auxiliary upper bounds, not original regular-F membership, changed real thresholds, or an extra analytic premise. The only resulting rank parameter is the derived `2 * Gamma`. The old Gaussian construction, deletion/rho charging, crossing/rho charging and clock argument are unchanged.

[RealTruncationUniformGaussianClock](../Boltzmann/Estimates/RealTruncationUniformGaussianClock.lean) uses the previously proved original real truncation atom-count bound and the existing crossing-threshold and logarithmic-loss absorption results. It supplies fixed constants and a positive epsilon threshold before the real scale sequence, molecule, velocities and omitted clocks are chosen. With `q = |log epsilon|`, one coefficient `B` controls both the original incoming velocity product and

`B * volume(projectedClockDomain(omitted)) <= (gamma^(-1/2) * C * tau)^|M| * q^(Cstar * (rho(M) + |omitted|))`.

The atom constant depends only on Gamma; the logarithmic exponent depends only on dimension, the total layer cap and the velocity-cutoff exponent. The positive threshold additionally includes the fixed width. The Gaussian parameter gamma lies in the printed interval `q^(-1) <= gamma <= 1`. Original rho, bottom ends and every omitted atom set are retained, including zero counts.

[RealTruncationSourceGaussian](../Boltzmann/Estimates/RealTruncationSourceGaussian.lean) places that same estimate on the actual scheduled regular joint source. Its existing source-AE contact and local-energy theorems supply conservation and O-slot copying internally. One B is chosen before all schedules and states; its entire clock family is retained. The original velocity-support cutoff remains explicit.

## Verification and remaining scope

All four new modules passed strict checks with trust zero, warnings as errors, no automatic implicit parameters and default resources. All six public declarations are covered by one standard-axiom audit. Exact source, dependency and audit hashes are in `tmp/CHAPTER6_REAL_TRUNCATION_GAUSSIAN_BATCH`. The source-input failure and receipt were preserved before repair.

Three missing old compiled dependencies were reused from the coordinator's verified integration source `538100c0b8c688802c358bf9f1cda35d09ca8962`. All 535 transitive project sources, the toolchain and package manifest were matched first; object hashes were verified before and after copying. No old source was recompiled, and the upstream cache and traces were not modified. The reuse record is distinct from the new strict-check receipts. The coordinator will validate the actual production dependency graph at integration.

The original full truncation reconstruction and Proposition-7.2 count, C1200 and C1201, are published on main at that same commit. The preceding [integral-sum batch](CHAPTER6_REAL_TRUNCATION_SUM_PROGRESS.md) reuses the count and is undergoing independent review as C1202. This new Gaussian batch awaits independent review and integration.

These results supply a genuine Gaussian/clock part of the per-class analysis. Remaining geometric cut gains, operator composition, coherent physical associated-integral realization, equation (3.20) and Proposition 6.3 are not inferred from it. The 3.17 whole-to-piece source issue, F-error top replacement scope and Proposition-7.5 printed-sign/physical-indicator interfaces remain separate. Chapters 5, 6 and 7 are not declared closed.
