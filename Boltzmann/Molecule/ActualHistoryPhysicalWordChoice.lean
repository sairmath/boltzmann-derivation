module

public import Boltzmann.Molecule.ActualHistoryPhysicalWordBranch

/-!
# A measurable finite choice of the exact history-filter physical branches

Choose the first genuinely admitted word in the supplied original list.
Every physical output is the original branch value. Joint measurability
uses precisely the history-filter source and the existing unchanged map;
no all-pair source or disjointness of the original word domains is assumed.
The original bounded-word catalogue remains the existing one, to be
supplied by the actual prescribed atom-count theorem in the flow consumer.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Set
noncomputable section

/-- List-priority choice from the SAME genuine physical branch sources.
Outside their union it is the identity, not an asserted physical flow. -/
def definition73HistoryPhysicalWordChoice
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M) (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ) :
    List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) →
      Configuration d M.lineCount → Configuration d M.lineCount
  | [], initial => initial
  | word :: words, initial =>
      if initial ∈ (definition73HistoryPhysicalWordBranch
          he rule labels initialClock queryClock word []).source then
        definition73HistoryPhysicalWordBranch
          he rule labels initialClock queryClock word [] initial
      else definition73HistoryPhysicalWordChoice he rule labels initialClock queryClock words initial

/-- The finite prioritized extension is jointly measurable in both real
clocks and every original physical coordinate, without support hypotheses. -/
theorem measurable_definition73HistoryPhysicalWordChoice_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M) (labels : NormalizedLineLabeling M)
    (words : List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2})) :
    Measurable (fun state : (ℝ × ℝ) × Configuration d M.lineCount =>
      definition73HistoryPhysicalWordChoice he rule labels state.1.1 state.1.2 words state.2) := by
  induction words with
  | nil => exact measurable_snd
  | cons word words ih =>
      exact Measurable.ite
        (measurableSet_definition73HistoryPhysicalWordBranch_source_joint he rule labels word [])
        (measurable_definition73HistoryPhysicalWordBranch_joint he rule labels word []) ih

/-- On the exact finite source union, the chosen output comes from one
admitted member of the original list. No original-source disjointness
or abstract measurable-selection hypothesis is introduced. -/
theorem definition73HistoryPhysicalWordChoice_eq_admitted
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (rule : Definition73HistoryWordRule M) (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (words : List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}))
    (initial : Configuration d M.lineCount)
    (covered : ∃ word ∈ words, initial ∈
      (definition73HistoryPhysicalWordBranch
        he rule labels initialClock queryClock word []).source) :
    ∃ word ∈ words,
      initial ∈ (definition73HistoryPhysicalWordBranch
        he rule labels initialClock queryClock word []).source ∧
      definition73HistoryPhysicalWordChoice he rule labels initialClock queryClock words initial =
        definition73HistoryPhysicalWordBranch
          he rule labels initialClock queryClock word [] initial := by
  induction words with
  | nil =>
      obtain ⟨word, member, _⟩ := covered
      exact False.elim (List.not_mem_nil member)
  | cons word words ih =>
      by_cases member : initial ∈ (definition73HistoryPhysicalWordBranch
          he rule labels initialClock queryClock word []).source
      · refine ⟨word, List.mem_cons_self, member, ?_⟩
        simp only [definition73HistoryPhysicalWordChoice, ite_eq_left member]
      · have tailCovered : ∃ other ∈ words, initial ∈
            (definition73HistoryPhysicalWordBranch
              he rule labels initialClock queryClock other []).source := by
          obtain ⟨other, inList, source⟩ := covered
          rcases List.mem_cons.mp inList with equal | inTail
          · subst other
            exact False.elim (member source)
          · exact ⟨other, inTail, source⟩
        obtain ⟨other, inTail, source, selected⟩ := ih tailCovered
        refine ⟨other, List.mem_cons_of_mem word inTail, source, ?_⟩
        simpa only [definition73HistoryPhysicalWordChoice, ite_eq_right member] using selected

end

end Boltzmann.Molecule
