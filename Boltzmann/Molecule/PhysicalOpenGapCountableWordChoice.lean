module

public import Boltzmann.Molecule.PhysicalOpenGapWordChoice
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# A jointly measurable choice from all genuine finite collision words

Locked source: arXiv:2408.07818v3, Definition 4.1 and the complete proof
of Proposition 4.5 in Appendix A, printed pages 35 and 186--188.
The original ordered-pair words form a countable family, without a
uniform length bound. Both physical clocks and every input coordinate
vary jointly. Each exact open-gap source and word map is measurable.

At a covered input, choose the least length bound with an admitted word,
then use the existing finite list-priority choice at that bound. Outside
the entire union, a separate measurable predicate makes bound zero
available. Measurable Nat.find proves joint measurability of the resulting
map; its covered values come from actually admitted ORIGINAL words.

Original sources may overlap and opposite pair orientations remain.
This is an implementation selection, not a disjoint physical partition,
actual E-realization, support equivalence, BFK bound or flow integral law.
Actual finite-history coverage and output rigidity are separate bridges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- There is ONE jointly measurable output selection from all finite
original collision words. On their exact source union, the selected output
is that of some genuinely admitted word, without any supplied length bound. -/
theorem exists_measurable_definition73PhysicalOpenGap_allWord_choice
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) :
    ∃ choice : (ℝ × ℝ) × Configuration d M.lineCount → Configuration d M.lineCount,
      Measurable choice ∧
        ∀ state : (ℝ × ℝ) × Configuration d M.lineCount,
          (∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            state.2 ∈ (definition73PhysicalOpenGapCollisionWordBranch
              he labels state.1.1 state.1.2 word).source) →
          ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            state.2 ∈ (definition73PhysicalOpenGapCollisionWordBranch
              he labels state.1.1 state.1.2 word).source ∧
            choice state =
              definition73PhysicalOpenGapCollisionWordBranch
                he labels state.1.1 state.1.2 word state.2 := by
  classical
  let State := (ℝ × ℝ) × Configuration d M.lineCount
  let Word := List {pair : M.Line × M.Line // pair.1 ≠ pair.2}
  let admitted (word : Word) (state : State) : Prop :=
    state.2 ∈ (definition73PhysicalOpenGapCollisionWordBranch
      he labels state.1.1 state.1.2 word).source
  have sourceMeasurable (word : Word) : MeasurableSet {state : State | admitted word state} :=
    measurableSet_definition73PhysicalOpenGapCollisionWordBranch_source_joint he labels word
  have coveredMeasurable : MeasurableSet {state : State | ∃ word : Word, admitted word state} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion sourceMeasurable
  have boundedMeasurable (bound : ℕ) :
      MeasurableSet {state : State | ∃ word : Word, word.length ≤ bound ∧ admitted word state} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro word
    by_cases bounded : word.length ≤ bound
    · simpa only [bounded, true_and] using sourceMeasurable word
    · simpa only [bounded, false_and, Set.ofPred_false] using MeasurableSet.empty
  let predicate (bound : ℕ) (state : State) : Prop :=
    (∃ word : Word, word.length ≤ bound ∧ admitted word state) ∨
      ¬ (∃ word : Word, admitted word state)
  have predicateMeasurable (bound : ℕ) :
      MeasurableSet {state : State | predicate bound state} :=
    (boundedMeasurable bound).union coveredMeasurable.compl
  have existsBound (state : State) : ∃ bound : ℕ, predicate bound state := by
    by_cases covered : ∃ word : Word, admitted word state
    · obtain ⟨word, source⟩ := covered
      exact ⟨word.length, Or.inl ⟨word, le_refl _, source⟩⟩
    · exact ⟨0, Or.inr covered⟩
  let candidate (bound : ℕ) (state : State) :=
    definition73PhysicalOpenGapWordChoice he labels state.1.1 state.1.2
      (definition73BoundedCollisionWords M bound) state.2
  have candidateMeasurable (bound : ℕ) : Measurable (candidate bound) :=
    measurable_definition73PhysicalOpenGapWordChoice_joint he labels
      (definition73BoundedCollisionWords M bound)
  let choice (state : State) := candidate (Nat.find (existsBound state)) state
  refine ⟨choice, Measurable.find candidateMeasurable predicateMeasurable existsBound, ?_⟩
  intro state covered
  have found := Nat.find_spec (existsBound state)
  rcases found with ⟨word, bounded, source⟩ | uncovered
  · obtain ⟨selected, _inList, selectedSource, output⟩ :=
      definition73PhysicalOpenGapWordChoice_eq_admitted he labels state.1.1 state.1.2
        (definition73BoundedCollisionWords M (Nat.find (existsBound state))) state.2
        ⟨word, (mem_definition73BoundedCollisionWords_iff _ word).mpr bounded, source⟩
    exact ⟨selected, selectedSource, output⟩
  · exact False.elim (uncovered covered)

end

end Boltzmann.Molecule
