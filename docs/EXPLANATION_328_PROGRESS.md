# Explanation batch 328: exact same-Run pending-edge accounting

Original P2 edges, defined outside the actual loop-entry broken-label family, are all pending at entry. No edge remains pending when intact labels are exhausted, and a step with zero label loss completes no edges. Actual pending-edge losses telescope along the same Run chain and literal head state.

These statements derive entry, terminal and cleanup conditions from the definitions; no independent ordering or prescribed output count is assumed.

Strict target and isolated four-public-declaration audit pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only.
