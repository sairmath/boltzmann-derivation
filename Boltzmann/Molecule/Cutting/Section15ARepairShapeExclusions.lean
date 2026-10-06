module

public import Boltzmann.Molecule.Cutting.Section15ARepairNativeClassification
public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionCountsLocal

/-!
# A-repair creates no exceptional B or FortyFour leaves

Source: Lemma 12.6 and Proposition 15.1. An actual repair block is either
one genuinely good A-piece or a genuinely good Three followed by Two.
These concrete alternatives, not elementary status alone, exclude B
and FortyFour. No physical goodness of unrepaired B-pieces is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

theorem Section15ARepairBlockGood.no_exceptional {M : RawIncidence} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior outputs} (good : M.Section15ARepairBlockGood d epsilon support prior outputs) :
    ∀ output ∈ outputs,
      ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  rcases good with ⟨first, rfl, aGood⟩ | ⟨first, second, rfl, three, two⟩
  · intro output member
    have equal := List.mem_singleton.mp member
    subst output
    exact first.1.incidence.section15Growth_shape_exclusions (Or.inr (Or.inr (Or.inr aGood.1)))
  · intro output member
    rcases List.mem_cons.mp member with equal | later
    · subst output
      exact first.1.incidence.section15Growth_shape_exclusions (Or.inr (Or.inl three.1))
    · have equal := List.mem_singleton.mp later
      subst output
      exact second.1.incidence.section15Growth_shape_exclusions (Or.inl two)

end
end Boltzmann.Molecule.RawIncidence
