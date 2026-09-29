# Explanation batch 1020: the actual local Proposition 14.2 cancellation

Four modules extend the fixed structural twist of batch 1019, following printed pages 169–170 of the locked v3 paper.

- `Section14TwistFreeEnds` derives that the selected highest outsider has two nonempty free top edges from the original path certificate and the unique fixed edge at the root atom. Both edges therefore belong to the actual integrated carrier E_*. Whole-molecule fullness is not assumed.
- `Section14TwistLocalIntegral` proves equality of the existing C/O regular-contact time marginals, including the no-contact case. The exact closed induction window is retained for both nonnegative and signed integrals.
- `Section14TwistStateIntegral` constructs the unchanged original four-port presentation after the twist. Projecting the actual raw atom-state kernels to all other original edges and all atom times gives identical measures. The full outgoing states are not equated.
- `Section14InputTwist` implements the actual (14.1) signed product of g over every bottom end, with the printed plus spatial shift and the literal strict time domain D. Its equality under the twist, independence of the two outgoing phase writes, signed local integral equality and cancellation with the actual overlap signs are proved. No cross-kind integral equality or target bound is assumed.

These are actual local results, not complete Proposition 14.2. Extending to the full graph, identifying the physical integral with the analytic construction, descending the choice to the original classes and cancelling their sum remain open. Chapters 14 and 15 are not claimed complete. Arbitrary old integral oracles do not supply the missing physical connection, and the old full equation-(7.8) minus convention is not substituted for (14.1).

Pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets were used throughout. Strict target passes: LocalIntegral 15.551s, FreeEnds 14.430s, StateIntegral 15.201s, InputTwist 14.023s. One isolated audit of all 19 public declarations passed in 25.037s with only a subset of propext, Classical.choice and Quot.sound. Unchanged target checks were not repeated for the audit; no full build was run.

Retained failed target logs record signed Dirac rewrite direction and elaboration repairs, one redundant reflexivity step, and delaying unification of two states until the goal fixed their values. No mathematical premise was strengthened. The four new modules, root import, declaration registry, axiom registry and this record are the exact eight production paths. Independent review and publication remain separate from these local passes. Continue Chapter 14 before Chapter 15; do not reopen the agreed Chapters 12–13 scope or stopped general 13.13.
