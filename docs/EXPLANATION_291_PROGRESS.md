# Explanation batch 291: actual auxiliary degree double count

Define a segment's original auxiliary degree by the M2 atoms whose exact singleton crossing family contains that canonical segment label. Double counting these actual incidences gives the sum of degrees over any selected label family as the sum of the selected endpoint counts over original M2 atoms.

If selected labels lie in a displayed broken family, each internal M2 contributes at most two, each boundary M2 at most one, and every outside M2 zero. This yields degreeSum <= 2*internalCount + boundaryCount. The already derived original incidence-forest count then gives degreeSum <= 2*labelCount + boundaryCount, with no degree-budget input.

Target and isolated public audit pass pinned Lean4.32.1 trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only. Reading the actual crowded threshold as this degree is next. Final13.2 gain,13.3 and original13.13/13.23 remain open.
