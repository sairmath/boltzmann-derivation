# Explanation batch 1067: exponential counting of original tree classes

The actual original Definition 14.1 order-n tree quotient now satisfies `Nat.card (Section14DescendantTreeClass n) ≤ 4096^n`, with a universal constant independent of all physical cutoffs. The sharper intermediate bound is `4^(5*n+1)`.

The code recursively reads the actual original root kind and both actual original child classes. Recursion terminates by the proved strict decrease of original atom order. Its exact size is `5*n+1` and each node has at most three children. Equal codes give equal orders, root kinds and child codes; induction and the complete original Definition 3.3 reconstruction from batch 1066 recover the original quotient class. The existing plane-tree count then bounds the finite image. No code-injectivity, class-count or reconstruction premise is added.

This closes the uniform exponential count needed in Proposition 14.4. Surjectivity onto arbitrary ordered child-class pairs, the finite/infinite summed recurrence and prescribed-solution identification remain open. Physical 14.2, integrated 14.5, positive-layer 6.1 and then Chapter 15 remain on the mainline. Chapters 12–13 stay closed in their agreed scope.

Three modules contain 227 source lines and eight public declarations. Pinned Lean 4.32.1 source checks passed in 19.518, 13.990 and 14.456 seconds; the isolated eight-declaration axiom audit passed in 33.666 seconds with only propext, Classical.choice and Quot.sound. Checks retained trust=0, warnings as errors, autoImplicit=false, default budgets and one own compiler. The failed count log was preserved before removing a redundant tactic. No successful unchanged source was rerun and no new agent, task, heartbeat or integral backend was introduced.
