module

public import Boltzmann.Molecule.OriginalSplittingIntegralSemantics
public import Boltzmann.Molecule.OriginalPointwiseNondegenerateCell

/-!
# Both literal nondegenerate splitting branches in the original integral


Locked Definition8.9 and the splitting step of Proposition8.18, printed70/74.
The existing classifier representation is realized by the literal strict-gap
event and its exact complement. Its measurability is proved from the original
coordinates. Both signed branches are retained; original paper-box support
supplies their source L1 and the exact sum with the unchanged epsilon factor.
No algorithmic selection, complement estimate, source-frontier nullity,
profile convergence or native cutting identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNondegenerateIntegralSplitting

open MeasureTheory HardSphere

noncomputable section

/-- The literal event and its complement, in the EXISTING splitting carrier. -/
def splitting {M : RawIncidence} {d : ℕ} (F G : M.Atom) (epsilon : ℝ) :
    RawIncidence.Splitting (Definition73AllEdgeRealAssociatedVariables d M) := by
  classical
  exact { numCases := 2, subCase := fun state =>
    if state ∈ OriginalPointwiseNondegenerateCell.cell F G epsilon then 0 else 1 }

/-- Coordinate measurability gives the actual classifying map, not a premise. -/
theorem measurable_classifier {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) : Measurable (splitting (d := d) F G epsilon).subCase := by
  classical
  exact Measurable.ite (OriginalPointwiseNondegenerateCell.measurableSet_cell F G epsilon)
    measurable_const measurable_const

/-- Equality goes to the complement: the selected event uses strict gaps. -/
theorem parts_eq_event_and_complement {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) :
    {state | (splitting (d := d) F G epsilon).Part (0 : Fin 2) state} =
        OriginalPointwiseNondegenerateCell.cell F G epsilon ∧
      {state | (splitting (d := d) F G epsilon).Part (1 : Fin 2) state} =
        (OriginalPointwiseNondegenerateCell.cell F G epsilon)ᶜ := by
  classical
  constructor <;> ext state <;>
    by_cases member : state ∈ OriginalPointwiseNondegenerateCell.cell F G epsilon <;>
      simp [RawIncidence.Splitting.Part, splitting, member]

/-- Both actual signed source integrals are L1 and add to the SAME original
integral, including its literal epsilon factor. Neither branch is dropped. -/
theorem integrable_and_scaled_integral_eq_two_branches
    (d : ℕ) (M : RawIncidence)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (centers : M.Edge → Position d) (R B : ℝ)
    (F G : M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R)) :
    let event := OriginalPointwiseNondegenerateCell.cell (d := d) F G epsilon
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d M epsilon
    Integrable Q source ∧ Integrable (event.indicator Q) source ∧
      Integrable (eventᶜ.indicator Q) source ∧
      (∫ state, Q state ∂source) = (∫ state, event.indicator Q state ∂source) +
        (∫ state, eventᶜ.indicator Q state ∂source) ∧
      factor * (∫ state, Q state ∂source) =
        factor * (∫ state, event.indicator Q state ∂source) +
          factor * (∫ state, eventᶜ.indicator Q state ∂source) := by
  classical
  dsimp only
  have result := OriginalSplittingIntegralSemantics.integrable_and_scaled_integral_eq_sum_parts
    d M schedule hpath presentations epsilon layers tau centers R B Q measurableQ bound support
    (splitting F G epsilon) (measurable_classifier F G epsilon)
  have parts := parts_eq_event_and_complement (d := d) F G epsilon
  have sumTwo (f : Fin (splitting (d := d) F G epsilon).numCases → ℝ) :
      (∑ j, f j) = f (0 : Fin 2) + f (1 : Fin 2) :=
    Fin.sum_univ_two f
  refine ⟨result.1, ?_, ?_, ?_, ?_⟩
  · simpa only [parts.1] using result.2.1 (0 : Fin 2)
  · simpa only [parts.2] using result.2.1 (1 : Fin 2)
  · simpa only [sumTwo, parts.1, parts.2] using result.2.2.1
  · simpa only [sumTwo, parts.1, parts.2] using result.2.2.2

end

end Boltzmann.Molecule.OriginalNondegenerateIntegralSplitting
