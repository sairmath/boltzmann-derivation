# Section 14.3 actual remainder-input gain and Gaussian allocation

Consumer: Point 1's input estimate for the actual subleading cut terms,
then Proposition 6.1 and Theorem 1.

The literal full Q is expanded over every original bottom-end subset V,
including empty and full V. Each term retains the complete strict time
indicator and original positive clock shift. Its absolute value satisfies
the corresponding finite sum bound.

The original Bol norm bound on the solution and the preceding-layer
remainder imply a pointwise bound on each actual mixed term. The remainder
gain is exactly epsilon^(theta_previous * |V|), with a power of the actual
solution bound for the complementary inputs. Finite norm and Gaussian
envelopes follow from the existing radius-sqrt(d) Bol norm theorem.

On EACH existing retained fixed-top fiber, original contact support gives
the whole-end energy identity and original readback fixes the actual root
phase. These produce all four Gaussian factors of (14.29): beta/(40 L)
at the root and on V, beta/2 on the other bottom ends, and the intermediate
beta on the other top ends. This uses the current output beta_ell required
by (6.2), with the same printed coefficients. No tree, zero-rho or regular
fixed-root condition is supplied. The whole input estimate is composed on
that same fiber; no new measure or source oracle is introduced.

Weight boundary: this proves the required current-beta allocation. It
does not assert the stronger intermediate-beta allocation printed before
(14.29). The locked PDF page 176 was visually checked: the printed extra
root Gaussian cannot be obtained from the stated energy balance when
V contains all bottom ends at that stronger output weight. Allocating at
the actual (6.2) output weight pays for that same extra factor. No change
to the target Proposition 6.1 weight or to the Gaussian constants is made.

Validation: all three sources pass in 40.894 / 35.636 / 25.260 seconds;
the isolated seven-declaration audit passes in 34.231 seconds with only
propext, Classical.choice and Quot.sound. Strict Lean 4.32.1, trust zero,
warnings as errors, autoImplicit disabled, default budgets; failed logs
preserved.

Boundary: this is the original input estimate before localization and
cuts. It does not prove the integrated subcase bound (14.28), the special
fixed-root regularization, positive-order physical IN identification,
Proposition 6.1 or Chapters 14 and 15.
