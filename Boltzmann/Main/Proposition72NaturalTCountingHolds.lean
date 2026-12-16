module

public import Boltzmann.Main.Proposition61ClassRateHeads
public import Boltzmann.Estimates.Proposition72NaturalTCounting

/-!
# The two Section 14.3 counting heads hold

Locked arXiv:2408.07818v3, Section 14.3, printed page 175: the count
`C^n |log eps|^{C* rho}` of the sub-leading molecules, "by the same proof of
Proposition 7.2".

The counting heads `CoveredSubleadingClassCount` and `CoveredErrorClassCount`
of `Proposition61ClassRateHeads` are exactly the natural-cap counts
`naturalTSubleadingCount` and `naturalTErrorCount` (whose fibers write out
`coveredMoleculeRho`). The constants are `C = 3125 * 2^33`, `L1 = 1`,
`K L = 2 e + 4` with `e = ((10 d)^2 + 1)^L (1 + 20 d) + 2`, and
`epsilon1 L = exp(-(Gamma + 2))`.

No rate head and no class sum is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

/-- The Section 14.3 count of the supported sub-leading `T` classes. -/
theorem coveredSubleadingClassCount_holds (d Gamma : ℕ) : CoveredSubleadingClassCount d Gamma :=
  Boltzmann.Estimates.Proposition72NaturalTCounting.naturalTSubleadingCount d Gamma

/-- The Section 14.3 count of the `T^err` classes. -/
theorem coveredErrorClassCount_holds (d Gamma : ℕ) : CoveredErrorClassCount d Gamma :=
  Boltzmann.Estimates.Proposition72NaturalTCounting.naturalTErrorCount d Gamma

end Boltzmann.Main
