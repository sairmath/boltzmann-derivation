module

public import Boltzmann.Molecule.Cutting.Section15FinalScaleFormula

/-!
# The Section 15 largeness threshold for `Γ`

Source: arXiv:2408.07818v3, Definition 1.6(3) on printed page 14 ("We fix
`Γ = Γ(d)` sufficiently large but depending only on `d`") and the proof of
Proposition 15.1 on printed pages 185--186, which uses `D · K_D < Γ`.

`section15FinalD d` is the printed `D` and `section15FinalScale d n` the printed
`K_(n+1)`, so `section15FinalScale d (D - 1)` is `K_D`.  Both depend only on `d`.
The threshold below is therefore an admissible instance of the paper's choice;
the final parameter selection takes `Γ` at least the maximum of all such
`d`-dependent thresholds.  This module only records the numeric condition; it
does not choose the parameters of Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- The smallest `Γ` for which the Proposition 15.1 hypothesis `D · K_D < Γ`
holds.  It depends only on the dimension. -/
def section15GammaThreshold (d : ℕ) : ℕ :=
  section15FinalD d * section15FinalScale d (section15FinalD d - 1) + 1

/-- Any `Γ` at or above the threshold satisfies the `gammaLarge` hypothesis of
`section15FinalNativeInputPartition`. -/
theorem section15_gammaLarge_of_threshold_le {d Gamma : ℕ}
    (h : section15GammaThreshold d ≤ Gamma) :
    section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma := by
  unfold section15GammaThreshold at h
  omega

/-- The threshold is exactly the first admissible value. -/
theorem section15_gammaLarge_iff_threshold_le {d Gamma : ℕ} :
    section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma ↔
      section15GammaThreshold d ≤ Gamma := by
  unfold section15GammaThreshold
  omega

end Boltzmann.Molecule
