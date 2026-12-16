module

public import Boltzmann.Molecule.Cutting.Section15RepairedATrace

/-!
# Original elementary records control all repaired output shapes

Source: Proposition 15.1 and Lemma 12.6. Positive degree is derived from
the original elementary predicates, not supplied as an extra physical
theorem. The recursive repaired trace keeps the exact Four multiplicity
and elementary status of every actual emitted leaf. These shape results
do not identify A-shapes with Good and do not erase the terminal leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

theorem section15_elementary_degree_positive {S A : Finset M.Atom}
    (shape : M.PieceIsElementary S A) {q : M.Atom} (member : q ∈ A) :
    0 < M.pieceDegree S A q := by
  rcases shape with ⟨a, carrier, degree, _⟩ | ⟨a, carrier, degree⟩ |
    ⟨a, carrier, degree⟩ | pair | ⟨a, b, _, carrier, _, atA, atB⟩
  · have equal : q = a := Finset.mem_singleton.mp (carrier ▸ member)
    rw [equal, degree]
    decide
  · have equal : q = a := Finset.mem_singleton.mp (carrier ▸ member)
    rw [equal, degree]
    decide
  · have equal : q = a := Finset.mem_singleton.mp (carrier ▸ member)
    rw [equal, degree]
    decide
  · rw [M.pieceDegree_eq_three_of_pieceIsThirtyThree pair q member]
    decide
  · rw [carrier] at member
    rcases Finset.mem_insert.mp member with rfl | equal
    · rw [atA]; decide
    · rw [Finset.mem_singleton.mp equal, atB]; decide

theorem section15RepairedFourCount_append {d : ℕ} (first second : List (ToyCutReadOutput M d)) :
    section15RepairedFourCount (first ++ second) =
      section15RepairedFourCount first + section15RepairedFourCount second := by
  simp only [section15RepairedFourCount, List.filter_append, List.length_append]

theorem Section15RepairedABlocks.elementary {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks} (trace : M.Section15RepairedABlocks d epsilon support prior records blocks)
    (shapes : ∀ entry ∈ records, M.PieceIsElementary entry.1 entry.2) :
    ∀ output ∈ blocks.flatten, output.1.incidence.PieceIsElementary Finset.univ Finset.univ := by
  induction trace with
  | nil => simp
  | @cons prior records blocks S A block nonempty bounded good elementary four exceptions tail ih =>
    intro output member
    rcases List.mem_append.mp member with here | later
    · exact elementary (shapes (S, A) List.mem_cons_self) output here
    · exact ih (fun entry member => shapes entry (List.mem_cons_of_mem _ member)) output later

theorem Section15RepairedABlocks.four_count {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks} (trace : M.Section15RepairedABlocks d epsilon support prior records blocks) :
    section15RepairedFourCount blocks.flatten =
      (records.filter fun entry => decide (M.PieceIsFour entry.1 entry.2)).length := by
  induction trace with
  | nil => simp [section15RepairedFourCount]
  | @cons prior records blocks S A block nonempty bounded good elementary four exceptions tail ih =>
    rw [List.flatten_cons, section15RepairedFourCount_append, four, ih]
    by_cases shape : M.PieceIsFour S A <;> simp [shape, Nat.add_comm]

theorem Section15RepairedABlocks.output_length {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks} (trace : M.Section15RepairedABlocks d epsilon support prior records blocks) :
    records.length ≤ blocks.flatten.length ∧ blocks.flatten.length ≤ 2 * records.length := by
  induction trace with
  | nil => simp
  | @cons prior records blocks S A block nonempty bounded good elementary four exceptions tail ih =>
    have positive : 0 < block.length := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem Section15RepairedABlocks.no_exceptional {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {prior records blocks} (trace : M.Section15RepairedABlocks d epsilon support prior records blocks)
    (excluded : ∀ entry ∈ records,
      ¬ M.PieceIsThirtyThreeB entry.1 entry.2 ∧ ¬ M.PieceIsFortyFour entry.1 entry.2) :
    ∀ output ∈ blocks.flatten,
      ¬ output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.1.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  induction trace with
  | nil => simp
  | @cons prior records blocks S A block nonempty bounded good elementary four exceptions tail ih =>
    intro output member
    rcases List.mem_append.mp member with here | later
    · exact exceptions (excluded (S, A) List.mem_cons_self) output here
    · exact ih (fun entry member => excluded entry (List.mem_cons_of_mem _ member)) output later

end
end Boltzmann.Molecule.RawIncidence
