# Statement review and freeze ledger

No paper-facing theorem is frozen in M0. A declaration becomes frozen only
after both a paper-to-Lean and a Lean-to-paper review pass.

## T-1: Theorem 1 and estimate (1.18)

| Field | Current record |
|---|---|
| Source | arXiv:2408.07818v3, printed page 6, Theorem 1, equations (1.13)-(1.18) |
| Lean candidate | `Boltzmann.MainConditionalStatement` |
| Status | reviewed quantifier skeleton; concrete model not frozen |
| Dimension | `d : ℕ`, `2 ≤ d` |
| Rate | `paperTheta d > 0`, using the explicit choice in (1.34) |
| Uniform parameters | `T ≥ 0`, `β > 0`, finite bounds `A` and `B₀` |
| Threshold dependency | `ε₀` is quantified before the external-input witness, `f₀`, and `f`; it may depend only on `d`, `T`, `β`, `A`, and `B₀` |
| Initial data | nonnegative, normalized mass one, and the exact weighted bounds (1.17) |
| Solution premise | a reviewed paper-facing solution predicate for (1.13), initial value `f₀`, and bound (1.16) |
| Uniform conclusion | all `t ∈ [0,T]` and positive `s : ℕ` with `(s : ℝ) ≤ |log ε|` |
| Error | the exact rescaled correlation from (1.7)-(1.11) minus the tensor product times `1_{D_s^ε}`, in `L¹(ℝ^(2ds))` |
| Representation bridges still required | hard-sphere flow, correlation function, paper solution predicate, indicator and `L¹` realization |
| Review evidence | source page visually inspected and extracted text cross-checked on 2026-08-06 |

The candidate separates the explicit-rate statement from the printed
existential-rate wording and proves the implication between them. This does
not yet certify the abstract model fields as exact paper definitions.

The external-input witness is deliberately quantified after `ε₀`. This makes
the paper's stated dependency restriction mechanical: neither a choice of
almost-everywhere flow totalization nor a proof object for the collision-count
input can influence the threshold.

## Freeze protocol

Each stable entry must record source version, printed page, section and number,
equations, fully qualified Lean declaration, assumptions, quantifier
dependencies, normalizations, representation bridges, status, reviewer, date,
and a statement hash.
