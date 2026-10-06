module

public import Boltzmann.Molecule.Cutting.ToyGoodnessSplitting
public import Boltzmann.Molecule.Cutting.ToyCutGoodnessRealization

/-!
# A binary source-input splitting and goodness of its actual cut outputs

Definition 8.8 splits the input by a finite indicator partition without
changing the molecule. Here the cell and its complement are both retained:
their inputs sum to the same original Q, and their actual reader supports
are a disjoint partition of its support. Definition 8.9 permits such a split
before cutting; Definition 9.4 evaluates goodness on a selected sub-case.

For the selected branch, the original uniform goodness predicate is
equivalent to goodness of the actual residual-only two-cut outputs, using
the composed reader of that same branch. This does not assert goodness of
the complement, a complete elementary cutting sequence, or any nonzero
integral or positive-measure contribution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The two literal indicator inputs retain both branches and partition the
same original reader support, with no change to the molecule or its labels. -/
theorem RawIncidence.toyCut_binary_input_partition (M : RawIncidence)
    (hfull : M.IsFull) (d : ℕ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (cell : Set (Definition73RealAssociatedVariables d M)) (hcell : MeasurableSet cell) :
    let coordinates := M.toyFullRealAssociatedReaderEquiv hfull d
    cell.indicator (fun _ => (1 : ℝ)) + cellᶜ.indicator (fun _ => (1 : ℝ)) =
        (fun _ => (1 : ℝ)) ∧
      cell.indicator Q + cellᶜ.indicator Q = Q ∧
      Measurable (cell.indicator Q) ∧ Measurable (cellᶜ.indicator Q) ∧
      Disjoint (coordinates '' Function.support (cell.indicator Q))
        (coordinates '' Function.support (cellᶜ.indicator Q)) ∧
      coordinates '' Function.support Q =
        (coordinates '' Function.support (cell.indicator Q)) ∪
          (coordinates '' Function.support (cellᶜ.indicator Q)) := by
  classical
  dsimp only
  refine ⟨Set.indicator_self_add_compl _ _, Set.indicator_self_add_compl _ _,
    hQ.indicator hcell, hQ.indicator hcell.compl, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨first, hfirst, rfl⟩ ⟨second, hsecond, heq⟩
    have heq' : second = first :=
      (M.toyFullRealAssociatedReaderEquiv hfull d).injective heq
    subst second
    exact (Set.support_indicator_subset hsecond) (Set.support_indicator_subset hfirst)
  · ext reader
    constructor
    · rintro ⟨input, hinput, rfl⟩
      by_cases hmem : input ∈ cell
      · apply Or.inl
        refine ⟨input, ?_, rfl⟩
        rw [Set.support_indicator]
        exact ⟨hmem, hinput⟩
      · apply Or.inr
        refine ⟨input, ?_, rfl⟩
        rw [Set.support_indicator]
        exact ⟨hmem, hinput⟩
    · rintro (⟨input, hinput, rfl⟩ | ⟨input, hinput, rfl⟩)
      · rw [Set.support_indicator] at hinput
        exact ⟨input, hinput.2, rfl⟩
      · rw [Set.support_indicator] at hinput
        exact ⟨input, hinput.2, rfl⟩

/-- Goodness on the selected literal input support is exactly goodness on
all actual two-cut outputs, read through the same original input variables.
The complementary input remains the separate branch of the binary partition. -/
theorem MoleculeData.toyCut_selected_input_goodness_iff_actual_two_cuts
    (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (hfull : data.incidence.IsFull) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (cell : Set (Definition73RealAssociatedVariables d data.incidence)) :
    let coordinates := data.incidence.toyFullRealAssociatedReaderEquiv hfull d
    data.incidence.ToyAllThirtyThreeGood data.layers d epsilon
        (coordinates '' Function.support (cell.indicator Q)) ↔
      ∀ A B : Finset data.incidence.Atom, Disjoint A B →
        (data.toyCutSecondOutput hdata A B true).incidence.PieceIsThirtyThree
          Finset.univ Finset.univ →
        (data.toyCutSecondOutput hdata A B true).incidence.ToyGoodThirtyThree
          (data.toyCutSecondOutput hdata A B true).layers d epsilon
          ((data.toyCutSecondOutputReader hdata A B true d ∘ coordinates) ''
            Function.support (cell.indicator Q)) Finset.univ Finset.univ := by
  dsimp only
  simpa only [Set.image_image, Function.comp_def] using
    data.toyCut_goodness_iff_actual_two_cuts hdata hC d epsilon
      ((data.incidence.toyFullRealAssociatedReaderEquiv hfull d) ''
        Function.support (cell.indicator Q))

end

end Boltzmann.Molecule
