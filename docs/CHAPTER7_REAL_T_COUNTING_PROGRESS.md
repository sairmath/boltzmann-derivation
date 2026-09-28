# Chapter 7: original real T quantitative counting endpoint

Source: Definition 3.20(3), printed page 32, and Proposition 7.2, printed
page 63. This completes the T case on the original real-scale source.
Together with the preceding regular-F endpoint, two of the four families
now have actual original-family quantitative counts. The two error families
and Proposition 7.5 remain unfinished.

[RealScaleTSource](../Boltzmann/Molecule/Section10/RealScaleTSource.lean)
records the original singleton interval, absence of initial links, unique
root labeled one, real component/cluster inequalities and exact forest
clauses. No size, coding or reconstruction conclusion is a field. A proved
one-way ceiling inclusion enters the existing exact-T predicate on the
SAME original molecule and carriers, without equating the two families.

[Section10RealScaleTSize](../Boltzmann/Estimates/Section10RealScaleTSize.lean)
reuses the existing exact-T complete raw atom/line carrier bounds and proves
their logarithmic bounds with the original real scales and original epsilon.
The common line cap is again the floor of the original proved size bound.

[Proposition72SingletonCoordinates](../Boltzmann/HardSphere/Proposition72SingletonCoordinates.lean)
reads the original singleton molecule directly, preserving its physical
layer index and all original atoms, edges, ports, lines and links. Existing
empty-edge owner injectivity and the induced-empty root theorem show that
every original empty edge fits the original crossing budget. Nine missing
local compiled dependencies of the existing empty-edge lemmas were rebuilt
unchanged; none of their source proofs was modified or duplicated.

[Proposition72TNumericProfile](../Boltzmann/HardSphere/Proposition72TNumericProfile.lean)
derives the exact original profile: initial support zero, crossing count one,
and `rho = 1 + R`. The actual bounded incidence reader therefore retains
the fixed original total atom count and exactly `rho-1` extra edges, as
well as every original empty edge. Rho positivity is a theorem of the T
source, not an extra assumption on the final statement.

[Proposition72TCompleteCode](../Boltzmann/HardSphere/Proposition72TCompleteCode.lean)
constructs and counts the WHOLE finite dependent carrier of bounded
incidence codes and singleton root subsets. It constructs the actual reader
and proves that equal codes recover the original full molecule-data and
root-labeled isomorphism. Initial links vanish by the source, and the
original unique root label is fixed to one. Consequently there is no extra
label-permutation or representative-choice factor. The original singleton
interval is preserved, not renumbered to a different physical layer.

[Proposition72TCodePowerBound](../Boltzmann/Estimates/Proposition72TCodePowerBound.lean)
bounds the entire code carrier by
`(3125 * 2^33)^m * q^((3e+5)rho)` when the explicit atom/line bounds are by
`q^e` and `q >= 2`. Zero atoms and the exact `rho-1` extra-edge exponent
are included; no replacement of `0^0` or positivity of m is used.

[Proposition72RealTCounting](../Boltzmann/Estimates/Proposition72RealTCounting.lean)
proves an actual injection of the ORIGINAL real T fixed-root, fixed-size,
fixed-rho quotient into that complete finite carrier. It obtains finiteness
and the displayed bound with `q = abs(log original epsilon)` and
`e = sizeExponent(d,L)`, deriving every numeric input from the original
source. Empty fibers, including rho zero and root sets incompatible with
the original unique root, are covered. No assumption on the size of H is
needed because the original T source fixes the unique root label to one.
The universal atom constant remains independent of d and L.

All seven modules passed strict trust-zero, warnings-as-errors and
no-autoImplicit checks at default resources. The full import-layer check
passed. Public declarations and the finite-carrier instance are audited;
successful receipts, source hashes, unchanged dependency rebuild receipts
and scoped English/link/registration checks are frozen in
`tmp/CHAPTER7_REAL_T_COUNTING_BATCH/review_manifest.json`.
Independent integration review remains separate from author checks.

The [original real truncation-size batch](CHAPTER7_REAL_TRUNCATION_SIZE_PROGRESS.md) reuses these completed results and supplies the remaining truncation family's complete atom/line/rho bounds and the same line cap. Its full exceptional-top encoding and quantitative count remain open.
