module

public import Boltzmann.Molecule.ActualTerminalNormalization
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The original epsilon factor on the actual complete-terminal word

Every leaf retains ALL complete components, including isolated empty edges.
Every actual cut concatenates the complete free block before the fixed block.
The existing production terminal-product theorem is read through precisely
this enumeration, not reproved on a replacement atom carrier or new tree.
This is scalar algebra only; no source, kernel or small-tree premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalEpsilonProduct

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalExecutionOrder

noncomputable section

/-- The literal free-before-fixed execution word carries the original
associated factor exactly once. Nonzero epsilon is the integer-power
premise; arbitrary dimension and negative nonzero epsilon are allowed. -/
theorem associatedEpsilonFactor_terminalExecutionOrder_prod
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) {epsilon : ℝ}
    (nonzero : epsilon ≠ 0) :
    ((terminalExecutionOrder tree).map (fun terminal =>
      definition73AssociatedEpsilonFactor d
        (terminalData tree terminal).incidence epsilon)).prod =
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  rw [terminalExecutionOrder, List.map_ofFn, List.prod_ofFn]
  exact ((terminalEquivFin tree).symm.prod_comp (fun terminal =>
    definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon)).trans
      (ActualTerminalNormalization.associatedEpsilonFactor_prod tree d nonzero)

end

end Boltzmann.Molecule.ActualTerminalEpsilonProduct
