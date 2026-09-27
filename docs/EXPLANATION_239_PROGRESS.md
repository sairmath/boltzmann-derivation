# Explanation batch 239: actual top ports bound lost crossings by twice the removed lower atoms

For every original UD crossing and every original lower atom on its maximal segment, prove that one of that atom's top ports belongs to the same segment. The proof orders the actual O-serial edge chain. The opposite orientation would propagate lower membership to the crossing's upper endpoint, contradicting the original UD no-reverse law.

Original crossing edge identities inject into the selected top ports, so at most two distinct original crossings pass through any one lower atom. The actual lost good-crossing set from batch 238 is contained in the union of these incidence sets over the actual missing lower atoms. Summing their cardinalities proves

`LostLowerCrossings(U,S).card ≤ 2 * (U.lower \ S).card`.

No output count, choice rule or numerical charge is a hypothesis. Only line-path well-formedness, the two-top-port arity and no-reverse source geometry are used. This is an independent factor-two charge. It is not the factor-one charge used by the printed proof of Proposition 13.13 and does not close that proposition.

The target and isolated public audit pass pinned Lean 4.32.1 trust-zero checking, warnings as errors, no auto-implicit parameters, default budgets and linters. The three public declarations use only propext, Classical.choice and Quot.sound and are registered.
