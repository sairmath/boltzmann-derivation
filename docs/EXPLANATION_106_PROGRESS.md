# Explanation batch 106: Definition 13.12(i) on the same actual trace

Every implemented upper two-connection on an actual free output decodes to
one on its source. Retained bottom ports preserve the original lower witnesses.
If their two original line identities coincided, original path uniqueness at
the same atom and side would force the two literal ports to coincide, hence
the two native lines would coincide too. Thus distinct native lines give the
required distinct original lines; no native exclusion is assumed.

Trace induction preserves emptiness of the implemented seed set under both
Stage 4 rules. The existing source/port equivalence then yields emptiness of
the original `proposition1218SourceUpperTwoConnections` on the same terminal
UD molecule. The final theorem consumes the trace and structural witnesses
already produced by batch105 rather than generating a second execution.

The module passed strict pinned Lean 4.32.1 compilation with default budgets
and linters. All three public declarations passed targeted trust-zero axiom
checks using only `propext`, `Classical.choice`, and `Quot.sound`.

Detached full lower-component cleanup remains necessary for Definition
13.12(ii); original Proposition 12.18 and Chapter 12–13 closure are not claimed.
