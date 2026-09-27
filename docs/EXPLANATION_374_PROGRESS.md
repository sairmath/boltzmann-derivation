# Explanation batch 374: lower MONO after actual-component deletion

Deleting an actual component from a current subset preserves every outside atom's port form. An intact segment meeting the deleted component lies entirely in that component, so deletion cannot change a surviving outside port. This is relative to the original current-state component and does not assume ambient segment closure.

Consequently the lower no-bottom-fixed-end property survives each component deletion. This supplies the MONO premise for the next actual component DOWN in the same chronological family execution.

Strict target and isolated two-public-declaration audit pass pinned Lean 4.32.1, trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only.
