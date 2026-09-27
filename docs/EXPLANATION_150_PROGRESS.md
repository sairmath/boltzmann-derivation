# Explanation batch 150: actual upper ordinary component balance

The surviving boundary set is defined by the original closure boundary and
the actual number of post-region marks in each boundary component. Every
boundary atom becomes degree three after the same actual region prefix.
The given upper single-component suffix therefore preserves it exactly
when its post-prefix component has at least two marks.

Every final component inside the original affected component is the whole
post-prefix component of one such surviving boundary atom. Forest geometry
makes this boundary-to-component map injective. Together with the proved
survival of every unrelated original component, this gives the exact set
decomposition and the natural balance: old ordinary count plus surviving
boundary count equals final ordinary count plus one, as in (13.10).

Both original actual traces are retained; no component bijection, endpoint,
confinement or numerical balance is a caller premise. The target and two
public audits pass pinned Lean 4.32.1 trust-zero checking, warnings as errors,
no auto-implicit parameters, default budgets and linters; only propext,
Classical.choice and Quot.sound occur.
