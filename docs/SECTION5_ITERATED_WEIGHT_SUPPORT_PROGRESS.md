# Ordered marked-integral support

`Boltzmann/HardSphere/Section5FullBoundedIteratedSupport.lean` propagates the
support established in `Section5FullBoundedMarkedSupport.lean` through actual
ordered nested integrals. Each step is the existing unchecked marked
equation-(5.42) integral, with its literal preceding root carrier, density,
epsilon factor and full-bounded Penrose operator. The complete preceding
output is its input; no product of scalar weights is substituted.

The existing linear operator maps zero to zero. If any selected piece is
non-full, its full-bounded zero extension annihilates that layer for every
input. Every subsequent step therefore remains zero. A nonzero terminal
value consequently proves fullness of every selected piece and freeness of
all consumed ends, without assumptions on intermediate nonzero values.

With the existing explicit numerical root caps and initial forest, that
nonzero value constructs `Section5Equation588.ConsumedFreeIndex` on the
unchanged original representative sequence. The original exact-F target and
literal terminal root finset remain unchanged. No required-label kernel or
forward-image equivalence is inserted.

The file does not identify this operator family with the physical
recurrence, replace the unsigned operator in (5.86), or prove orbit/class
multiplicities in (5.87). It inserts no factorial convention into the
representative-level term and does not claim chapter closure. Its support
argument requires no integrability or real-series summability assumptions.

Validation uses Lean 4.32.1, trust level zero, warnings as errors, disabled
implicit variables and default resource budgets. All six public declarations
are registered for the targeted axiom audit; only `propext`,
`Classical.choice` and `Quot.sound` are permitted.
