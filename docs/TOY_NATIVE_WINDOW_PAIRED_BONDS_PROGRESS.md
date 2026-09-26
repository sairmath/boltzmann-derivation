# Paired bonds on the actual native free window

`Boltzmann/Molecule/Cutting/ToyNativeWindowPairedBonds.lean` identifies the
complete original paired-cross-bond carrier with the native carrier of the
existing `toyCutOutput`. It uses the actual port and edge-copy decoders,
preserves both endpoints, reflects connectivity inside the selected lower
region, and derives exact cardinality from that bijection. Original edge
phases and both endpoint clocks are read back on every associated state.
The selected-layer specialization proves region containment itself.

The result adds no fullness, C-only, tree, upper-incidence, nonzero-weight or
numerical premise. It preserves the original selected regions and rho.
It is compatible with the existing actual outside-window toy runs and
transfers established paired-bond bounds to their native output.

This is not a proof of the coefficient-one claim in Proposition 11.24 or
of Chapter 11 as a whole. The retained-proportion estimate is sufficient
for the comparable-quantity convention of Definition 11.1, once the actual
forest execution and its gain are supplied. Shared forest preprocessing,
goodness transport and concatenation of actual runs remain to be connected.
The general C/O native cut used by Proposition 12.18 is a separate output;
compatibility with that output is not assumed here.

The exact source passed strict Lean 4.32.1 compilation and an audit of all
ten public declarations at trust level zero, with warnings as errors,
autoImplicit disabled and default budgets. Only propext, Classical.choice
and Quot.sound are allowed. Integration reruns the repository checks.
