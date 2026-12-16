module

public import Boltzmann.Estimates.Section14TreeClassInputIntegral
public import Boltzmann.Molecule.Section14TreeClassRootSplit

/-! # Proposition 14.4: the actual input attached to an original branch class -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The original empty branch contributes the initial input; an occupied
branch contributes its existing signed original tree-class integral.
Consumer: the class-valued root recursion in P14.4, then P6.1/Theorem1. -/
def section14TreeBranchSignedInput {d : ℕ} (branch : Section14TreeBranchClass)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  match branch with
  | none => input rootPhase
  | some tree => section14TreeClassSignedInput tree.2 tau time input rootPhase

end
end Boltzmann.Molecule
