module

public import Boltzmann.Main.Section15SuppliedClassRateTheoremOne
public import Boltzmann.HardSphere.AlexanderOriginalRegularityInput

/-!
# Theorem 1 holds

Locked arXiv:2408.07818v3: Theorem 1 and equation (1.18), printed pages 6--7,
with the dimension-only exponent (1.34), printed page 14; the proof of
Theorem 1 assuming Propositions 6.1--6.3, printed page 62; Proposition 6.3,
printed page 61, and its proof assuming Proposition 15.1, printed pages
177--179.

The Section 15 supplied-class rate holds at the Section 15 scale
`Gamma = section15GammaThreshold d`, and with the proved covered
Proposition 6.1 and the proved Section 9.2 rate it gives the explicit-rate
target for every dimension `d ≥ 2`
(`Section15SuppliedClassRateTheoremOne.theoremOneClassicalExplicitRateStatement_holds`).
This module states the three packaged forms of `TheoremOneClassicalStatement`
for every `d`; the full packaging takes the constructed Alexander/BFK
original-flow regularity input `alexanderOriginalHardSphereRegularityInput`.

## What is proved

* `theoremOneClassicalExplicitRate`: equation (1.18) at the rate
  `epsilon ^ paperTheta d`, for every `d` (the statement quantifies over
  `2 ≤ d`).
* `theoremOneClassicalRelative`: the printed form, with an existential
  dimension-only rate.
* `theoremOneClassicalWithGlobalRegularity`: the full packaging, which also
  asserts that the original-flow regularity input exists.

## Scope

The solution class is the explicit classical-along-characteristics convention
of `TheoremOneClassicalStatement`; an equivalence with a more general solution
class of the source is not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.HardSphere

/-- **Theorem 1**: equation (1.18) at the explicit rate (1.34). -/
theorem theoremOneClassicalExplicitRate (d : ℕ) : TheoremOneClassicalExplicitRateStatement d :=
  fun hd => Section15SuppliedClassRateTheoremOne.theoremOneClassicalExplicitRateStatement_holds d hd hd

/-- **Theorem 1** in the printed form, with an existential dimension-only
rate. -/
theorem theoremOneClassicalRelative (d : ℕ) : TheoremOneClassicalRelativeStatement d :=
  theoremOneClassicalExplicitRateStatement_implies_relative (theoremOneClassicalExplicitRate d)

/-- **Theorem 1** together with the existence of the original-flow
regularity input, supplied by the constructed Alexander/BFK input. -/
theorem theoremOneClassicalWithGlobalRegularity (d : ℕ) :
    TheoremOneClassicalWithGlobalRegularityStatement d :=
  theoremOneClassicalWithGlobalRegularityStatement_of_explicitRate
    alexanderOriginalHardSphereRegularityInput (theoremOneClassicalExplicitRate d)

end Boltzmann.Main
