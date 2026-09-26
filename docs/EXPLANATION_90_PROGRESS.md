# Explanation batch 90: actual UD-boundary count uses the initial upper budget

If the unique boundary is a UD connection, one endpoint is lower and
therefore it cannot be a bond internal to the upper layer. No upper bond
crosses A. Membership in A is consequently constant on each original
upper component. The unique boundary also makes A nonempty, so choosing
an atom in A gives a whole original upper component contained in A.

This removed component is absent from the literal native-upper component
injection: a representative of any native upper component decodes outside
A. The injection thus gives a strict upper-component decrease on every
UD-boundary step and a nonincrease on every other step.

Induction on the already constructed actual execution relation telescopes
that potential. Its exact UD-boundary counter n plus the terminal upper
component count is at most the initial upper component count. This theorem
applies to the same stored execution; it neither chooses another run nor
assumes an external operation-count certificate.

The new module passed strict pinned Lean 4.32.1 compilation with default
budgets and linters. Both public declarations passed targeted trust-zero
axioms checks using only `propext`, `Classical.choice`, and `Quot.sound`.

The next source consumer combines this count with its same generated
trace and GoodUD bound. The isolated rule and phase-dependent weak
degeneracy remain open.
