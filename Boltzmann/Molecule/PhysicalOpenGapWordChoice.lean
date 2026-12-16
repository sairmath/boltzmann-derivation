module

public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch
public import Mathlib.Data.Set.Finite.List

/-!
# A measurable finite choice of genuine physical open-gap branches

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
Use the literal finite list of original ordered-distinct-line words with
a prescribed length bound. From any supplied finite list, choose the first
word whose genuine physical open-gap source contains the input, and use
the identity only when no such word exists.

Both clocks and EVERY physical coordinate vary jointly in the resulting
measurability theorem. On the union of these exact sources the output is
proved to come from one admitted word IN THE LIST. No disjointness of the
original word sources is assumed: the list priority is an implementation
choice, not uniqueness of collision codes.

This constructs a measurable total extension of a finite branch family,
not a physical flow. Actual reductions need their own coverage and
output-rigidity bridges. The finite measurable source union is not claimed
to equal actual reduction support; no converse realization, flow existence,
global volume law or paper quantitative estimate follows here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/-- The actual original-line ordered-pair words with the stated length
bound, enumerated once by the finite set of bounded lists. -/
def definition73BoundedCollisionWords (M : RawIncidence) (bound : ℕ) :
    List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :=
  (List.finite_length_le {pair : M.Line × M.Line // pair.1 ≠ pair.2} bound).toFinset.toList

/-- Exact membership, not an assumed enumeration of a larger carrier. -/
theorem mem_definition73BoundedCollisionWords_iff
    {M : RawIncidence} (bound : ℕ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    word ∈ definition73BoundedCollisionWords M bound ↔ word.length ≤ bound := by
  simp only [definition73BoundedCollisionWords, Finset.mem_toList,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The totalized physical word map is jointly measurable in BOTH clocks
and the full physical input. Its genuine gated source is unchanged. -/
theorem measurable_definition73PhysicalOpenGapCollisionWordBranch_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    Measurable (fun state : (ℝ × ℝ) × Configuration d M.lineCount =>
      definition73PhysicalOpenGapCollisionWordBranch
        he labels state.1.1 state.1.2 word state.2) := by
  let State := (ℝ × ℝ) × Configuration d M.lineCount
  have chart : Measurable (fun state : State =>
      definition73PhysicalLineClockMeasurableEquiv labels state.1.1 state.2) := by
    apply Measurable.of_eval
    intro line
    have particle : Measurable (fun state : State => state.2 (labels line)) :=
      (measurable_pi_apply (labels line)).comp measurable_snd
    have clock : Measurable (fun state : State => -state.1.1) :=
      (measurable_fst.comp measurable_fst).neg
    change Measurable (fun state : State =>
      ((state.2 (labels line)).1 + (-state.1.1) • (state.2 (labels line)).2,
        (state.2 (labels line)).2))
    exact (particle.fst.add (clock.smul particle.snd)).prodMk particle.snd
  let output (state : State) :=
    definition73ActualCollisionWordBranch he word
      (definition73PhysicalLineClockMeasurableEquiv labels state.1.1 state.2)
  have outputMeasurable : Measurable output :=
    (definition73ActualCollisionWordBranch_measurableData he word).1.comp chart
  apply Measurable.of_eval
  intro particle
  have phase : Measurable (fun state : State => output state (labels.symm particle)) :=
    (measurable_pi_apply (labels.symm particle)).comp outputMeasurable
  have clock : Measurable (fun state : State => state.1.2) :=
    measurable_snd.comp measurable_fst
  change Measurable (fun state : State =>
    (definition73PhysicalLineClockMeasurableEquiv labels state.1.2).symm
      (output state) particle)
  simp only [definition73PhysicalLineClockMeasurableEquiv_symm_apply]
  change Measurable (fun state : State =>
    ((output state (labels.symm particle)).1 +
        state.1.2 • (output state (labels.symm particle)).2,
      (output state (labels.symm particle)).2))
  exact (phase.fst.add (clock.smul phase.snd)).prodMk phase.snd

/-- List-priority choice from the SAME genuine physical branch sources.
Outside their union it is the identity, not an asserted physical flow. -/
def definition73PhysicalOpenGapWordChoice
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ) :
    List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) →
      Configuration d M.lineCount → Configuration d M.lineCount
  | [], initial => initial
  | word :: words, initial =>
      if initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
          he labels initialClock queryClock word).source then
        definition73PhysicalOpenGapCollisionWordBranch
          he labels initialClock queryClock word initial
      else definition73PhysicalOpenGapWordChoice he labels initialClock queryClock words initial

/-- The finite prioritized extension is jointly measurable in both real
clocks and every original physical coordinate, without support hypotheses. -/
theorem measurable_definition73PhysicalOpenGapWordChoice_joint
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (words : List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2})) :
    Measurable (fun state : (ℝ × ℝ) × Configuration d M.lineCount =>
      definition73PhysicalOpenGapWordChoice he labels state.1.1 state.1.2 words state.2) := by
  induction words with
  | nil => exact measurable_snd
  | cons word words ih =>
      exact Measurable.ite
        (measurableSet_definition73PhysicalOpenGapCollisionWordBranch_source_joint he labels word)
        (measurable_definition73PhysicalOpenGapCollisionWordBranch_joint he labels word) ih

/-- On the exact finite source union, the chosen output comes from one
admitted member of the original list. No original-source disjointness
or abstract measurable-selection hypothesis is introduced. -/
theorem definition73PhysicalOpenGapWordChoice_eq_admitted
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (words : List (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}))
    (initial : Configuration d M.lineCount)
    (covered : ∃ word ∈ words, initial ∈
      (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock word).source) :
    ∃ word ∈ words,
      initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock word).source ∧
      definition73PhysicalOpenGapWordChoice he labels initialClock queryClock words initial =
        definition73PhysicalOpenGapCollisionWordBranch
          he labels initialClock queryClock word initial := by
  induction words with
  | nil =>
      obtain ⟨word, member, _⟩ := covered
      exact False.elim (List.not_mem_nil member)
  | cons word words ih =>
      by_cases member : initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
          he labels initialClock queryClock word).source
      · refine ⟨word, List.mem_cons_self, member, ?_⟩
        simp only [definition73PhysicalOpenGapWordChoice, ite_eq_left member]
      · have tailCovered : ∃ other ∈ words, initial ∈
            (definition73PhysicalOpenGapCollisionWordBranch
              he labels initialClock queryClock other).source := by
          obtain ⟨other, inList, source⟩ := covered
          rcases List.mem_cons.mp inList with equal | inTail
          · subst other
            exact False.elim (member source)
          · exact ⟨other, inTail, source⟩
        obtain ⟨other, inTail, source, selected⟩ := ih tailCovered
        refine ⟨other, List.mem_cons_of_mem word inTail, source, ?_⟩
        simpa only [definition73PhysicalOpenGapWordChoice, ite_eq_right member] using selected

end

end Boltzmann.Molecule
