module

public import Boltzmann.Estimates.Prop1215OptionTwoOriginalVFixedSingleton
public import Boltzmann.Estimates.Prop1215OptionTwoFirstFreeTree
public import Boltzmann.Estimates.Prop1215OptionTwoOriginalG

/-!
# Every actual Option 2 component DOWN has only singleton pieces

Construct the printed fixed/free family inside the same first free
molecule. Fixed branches have only Three pieces; free branches have only
Three/Four pieces with precisely one Four. All actual counted executions
have zero Two and pair counters, and their actual Four sum is original G.
This does not yet concatenate the component family in global chronology.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem singleton_no_exceptional {M : RawIncidence} (T : M.proposition1217Tally)
    (shapes : ∀ sa ∈ T.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2) :
    T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  have excludes sa member := p1218_lower_finish_noExceptional
    ((shapes sa member).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h))))
  constructor
  · change T.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excludes sa member).1
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excludes sa member).2

/-- The printed fixed/free choice constructs one actual DOWN per original
V component, and the sum of their actual Four counters is original G. -/
theorem q1215_option2_actual_singleton_component_family
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := data.incidence.definition1214LayerV hbond R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let core := generalCutOutputData data wf first true
    let wfCore := generalCutOutputData_wellFormed data wf first true
    let atoms := generalCutOutputAtomEquiv data wf first true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ V)
    let chosen := fun c : data.incidence.BondComponent V =>
      data.incidence.definition1214Option2CutAsFixed hbond R lower upper Y c
    let piece := fun c (d : core.incidence.BondComponent B) =>
      if chosen c then generalCutOutputData core wfCore (core.incidence.componentOfClass B d)ᶜ false
      else generalCutOutputData core wfCore (core.incidence.componentOfClass B d) true
    ∃ d : data.incidence.BondComponent V → core.incidence.BondComponent B,
      (∀ c a, a ∈ core.incidence.componentOfClass B (d c) ↔
        (atoms a).val ∈ data.incidence.componentOfClass V c) ∧
      ∃ (fin : ∀ c, DownState (piece c (d c)).incidence)
        (T : ∀ c, (piece c (d c)).incidence.proposition1217Tally),
        (∀ c, (piece c (d c)).incidence.DownCountedRun (piece c (d c)).incidence.initialDownState
            (fin c) 0 (if chosen c then 0 else 1) 0 ∧
          (fin c).remaining = ∅ ∧ (T c).start = Finset.univ ∧
          (piece c (d c)).incidence.proposition133DownRecordedRun
            (piece c (d c)).incidence.initialDownState (T c).steps (fin c) ∧
          (T c).fourCount = (if chosen c then 0 else 1) ∧
          (T c).thirtyThreeBCount = 0 ∧ (T c).fortyFourCount = 0 ∧
          (∀ sa ∈ (T c).steps, (piece c (d c)).incidence.PieceIsThree sa.1 sa.2 ∨
            (piece c (d c)).incidence.PieceIsFour sa.1 sa.2) ∧
          (chosen c → ∀ sa ∈ (T c).steps, (piece c (d c)).incidence.PieceIsThree sa.1 sa.2)) ∧
        (∑ c, (T c).fourCount) = data.incidence.definition1214LayerG hbond R lower upper Y := by
  classical
  intro hbond V first core wfCore atoms B chosen piece
  let execution (N : MoleculeData) (f : ℕ) (fixed : Prop) : Prop :=
    ∃ (fin : DownState N.incidence) (T : N.incidence.proposition1217Tally),
      N.incidence.DownCountedRun N.incidence.initialDownState fin 0 f 0 ∧
      fin.remaining = ∅ ∧ T.start = Finset.univ ∧
      N.incidence.proposition133DownRecordedRun N.incidence.initialDownState T.steps fin ∧
      T.fourCount = f ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, N.incidence.PieceIsThree sa.1 sa.2 ∨ N.incidence.PieceIsFour sa.1 sa.2) ∧
      (fixed → ∀ sa ∈ T.steps, N.incidence.PieceIsThree sa.1 sa.2)
  have each (c : data.incidence.BondComponent V) :
      ∃ d : core.incidence.BondComponent B,
        (∀ a, a ∈ core.incidence.componentOfClass B d ↔ (atoms a).val ∈ data.incidence.componentOfClass V c) ∧
        ∃ (fin : DownState (piece c d).incidence) (T : (piece c d).incidence.proposition1217Tally),
          (piece c d).incidence.DownCountedRun (piece c d).incidence.initialDownState fin 0
            (if chosen c then 0 else 1) 0 ∧
          fin.remaining = ∅ ∧ T.start = Finset.univ ∧
          (piece c d).incidence.proposition133DownRecordedRun (piece c d).incidence.initialDownState T.steps fin ∧
          T.fourCount = (if chosen c then 0 else 1) ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
          (∀ sa ∈ T.steps,
            (piece c d).incidence.PieceIsThree sa.1 sa.2 ∨ (piece c d).incidence.PieceIsFour sa.1 sa.2) ∧
          (chosen c → ∀ sa ∈ T.steps, (piece c d).incidence.PieceIsThree sa.1 sa.2) := by
    by_cases fixed : chosen c
    · obtain ⟨d, members, fin, T, run, finish, start, recorded, count, three⟩ :=
        q1215_option2_original_V_fixed_singleton_down data wf regular noTwo full R empty ordered
          lower upper loHi Y forest c fixed
      have shapes sa member := Or.inl (b := (generalCutOutputData core wfCore
        (core.incidence.componentOfClass B d)ᶜ false).incidence.PieceIsFour sa.1 sa.2) (three sa member)
      obtain ⟨noB, no44⟩ := singleton_no_exceptional T shapes
      refine ⟨d, members, ?_⟩
      change execution (piece c d) (if chosen c then 0 else 1) (chosen c)
      have same : piece c d = generalCutOutputData core wfCore
          (core.incidence.componentOfClass B d)ᶜ false := ite_eq_left fixed
      rw [same, ite_eq_left fixed]
      exact ⟨fin, T, run, finish, start, recorded, count, noB, no44, shapes, fun _ => three⟩
    · obtain ⟨d, members, _boundary, fin, T, run, finish, start, recorded, count, shapes⟩ :=
        q1215_option2_first_free_component_down data wf regular noTwo full R empty ordered
          lower upper loHi Y forest c
      obtain ⟨noB, no44⟩ := singleton_no_exceptional T shapes
      refine ⟨d, members, ?_⟩
      change execution (piece c d) (if chosen c then 0 else 1) (chosen c)
      have same : piece c d = generalCutOutputData core wfCore
          (core.incidence.componentOfClass B d) true := ite_eq_right fixed
      rw [same, ite_eq_right fixed]
      exact ⟨fin, T, run, finish, start, recorded, count, noB, no44, shapes,
        fun impossible => False.elim (fixed impossible)⟩
  choose d members fin T laws using each
  refine ⟨d, members, fin, T, laws, ?_⟩
  have counts (c : data.incidence.BondComponent V) : (T c).fourCount = if chosen c then 0 else 1 :=
    (laws c).2.2.2.2.1
  calc
    (∑ c, (T c).fourCount) = ∑ c, if chosen c then 0 else 1 := Finset.sum_congr rfl (fun c _ => counts c)
    _ = (Finset.univ.filter (fun c => ¬ chosen c)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases fixed : chosen c <;> simp only [fixed, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    _ = data.incidence.definition1214LayerG hbond R lower upper Y :=
      q1215_option2_original_free_count_eq_G hbond R lower upper Y yMiddle

end Boltzmann.HardSphere
