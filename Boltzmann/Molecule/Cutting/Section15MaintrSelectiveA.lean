module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveBlocks

/-!
# Actual A-repair blocks supply selective MAINTR witnesses

Source: Lemma 12.6 and Proposition 15.10(2). The constructed A-repair
alternatives provide a first good leaf, and any thirty-three leaf in the
block is genuinely good. The weak-three/two alternative creates no extra
thirty-three output. This is a local consequence of the real repair, not
an assumed final inventory or global count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical

theorem Section15ARepairBlockGood.selective_witness {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)} {prior outputs}
    (good : M.Section15ARepairBlockGood d epsilon support prior outputs) :
    ∃ before output after, outputs = before ++ output :: after ∧
      M.Section15SelectiveRawGood d epsilon support (prior ++ before) output := by
  rcases good with ⟨first, equal, goodA⟩ | ⟨first, second, equal, weak, _⟩
  · refine ⟨[], first, [], equal, ?_⟩
    exact Or.inl (Or.inl goodA)
  · refine ⟨[], first, [second], equal, ?_⟩
    exact Or.inr (by simpa using weak)

theorem Section15ARepairBlockGood.selective_pairs {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)} {prior outputs}
    (good : M.Section15ARepairBlockGood d epsilon support prior outputs) :
    ∀ output ∈ outputs, output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ := by
  rcases good with ⟨first, equal, goodA⟩ | ⟨first, second, equal, weak, two⟩
  · subst outputs
    intro output member _
    have same := List.mem_singleton.mp member
    subst output
    exact Or.inl goodA
  · subst outputs
    intro output member pair
    rcases List.mem_cons.mp member with same | later
    · subst output
      have one := first.1.incidence.card_eq_one_of_pieceIsThree weak.1
      have two := first.1.incidence.card_eq_two_of_pieceIsThirtyThree pair
      omega
    · have same := List.mem_singleton.mp later
      subst output
      have one := second.1.incidence.card_eq_one_of_pieceIsTwo two
      have pairCard := second.1.incidence.card_eq_two_of_pieceIsThirtyThree pair
      omega

end
end Boltzmann.Molecule.RawIncidence
