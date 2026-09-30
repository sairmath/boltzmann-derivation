# Explanation 1134: actual all-bottom mixed-input localization

Consumer: Section 14.3 Point 2, providing the actual localized inputs
for Proposition 9.9, (14.28), Proposition 6.1 and Theorem 1.

Every original bottom end receives its own lattice center and its own
Maxwellian exponent. Existing finite-product Tonelli proves that the sum
of cell coefficients is exactly the product of the original input Bol
norms. The measurable Gaussian majorants retain the entire strict time
domain and velocity cutoff. Their original bottom positions lie in the
explicit shifted spatial balls; the plus clock shift is never dropped.

The literal V-selected signed input is reindexed over the same original
bottom-end carrier. The solution bound and previous-layer remainder bound
then give total cell coefficient at most epsilon^(theta_previous * |V|)
times the remaining solution amplitudes. Selected and unselected factors
retain their different original Gaussian weights. These are constructed
pieces, not assumed localization or coefficient bounds.

Positivity and Tonelli carry these pieces through the actual Point 4
regularized density at every supplied root. The existing Bol summation
proof is exported without changing its private proof or its original tree
consumer. Thus the original cutoff mixed-input Bol norm is bounded by the
same sum of coefficient times actual localized regularized Bol norms.
No kernel, source law, or output estimate is replaced or assumed.

Strict Lean 4.32.1 trust zero, Werror, autoImplicit false, default budgets:
five targets PASS 24.441 / 23.936 / 20.129 / 20.638 / 19.170 seconds.
Five new public declarations and the original tree consumer audited:
22.118 seconds, using only propext, Classical.choice and Quot.sound. All failed source/log pairs preserved before repair;
no budget was raised.

Velocity-cutoff removal, the quantitative localized subcase estimates and
full Proposition 9.9 application, physical prescribed IN identification,
(14.28) and Proposition 6.1 remain open. Chapter 14 is not claimed closed;
Chapter 15 follows it. Review and integration are pending.
