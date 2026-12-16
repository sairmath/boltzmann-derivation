module

public import Boltzmann.Molecule.Definition73GrowingHistoryTimeCovariance
public import Mathlib.Data.Fin.Embedding

/-!
# Exact finite selected-clock restoration on the actual growing history

The selected coordinates are a literal Finset of already visited original
schedule positions. Their clock tuple has precisely that subtype as domain.
Restoration changes only those signed real clocks, retaining all original
bottoms, ordered phase pairs and every nonselected time. It is jointly
measurable in that tuple and the complete original history.

The old selected carrier embeds by the actual Fin.castSucc when a full
output is appended. Its explicitly transported subtype clock tuple gives
the exact append square. Inserting the newly appended slot then agrees
with restoring all old clocks and appending the same pair at its new time.
Empty selections, full selections, empty original ends and dimension zero
are included. No clock law, product independence, physical acceptance,
kernel mass or source-measure equality is asserted by this coordinate algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SelectedClockRestoration

open Classical MeasureTheory GrowingHistoryTimeCovariance

noncomputable section

variable {M : RawIncidence} {d count : ℕ}

/-- Reinsert the selected clocks in their SAME original schedule slots. -/
def restoreClocks (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    Definition73GrowingHistoryPrefix d M count :=
  (history.1, fun position =>
    ((history.2 position).1,
      if selected : position ∈ selection then clocks ⟨position, selected⟩
      else (history.2 position).2))

theorem measurable_restoreClocks_joint (selection : Finset (Fin count)) :
    Measurable (fun point : (selection → ℝ) × Definition73GrowingHistoryPrefix d M count =>
      restoreClocks selection point.1 point.2) := by
  unfold restoreClocks
  apply Measurable.prodMk (measurable_fst.comp measurable_snd)
  apply Measurable.of_eval
  intro position
  by_cases selected : position ∈ selection
  · simp only [dite_eq_left selected]
    fun_prop
  · simp only [dite_eq_right selected]
    fun_prop

theorem measurable_restoreClocks (selection : Finset (Fin count))
    (clocks : selection → ℝ) :
    Measurable (restoreClocks (d := d) (M := M) selection clocks) :=
  (measurable_restoreClocks_joint selection).comp
    (measurable_const.prodMk measurable_id)

theorem restoreClocks_bottom (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    (restoreClocks selection clocks history).1 = history.1 := rfl

theorem restoreClocks_phasePair (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) (position : Fin count) :
    ((restoreClocks selection clocks history).2 position).1 = (history.2 position).1 := rfl

theorem restoreClocks_selected (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) (position : selection) :
    ((restoreClocks selection clocks history).2 position.val).2 = clocks position := by
  simp only [restoreClocks, dite_eq_left position.property]

theorem restoreClocks_unselected (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) (position : Fin count)
    (unselected : position ∉ selection) :
    (restoreClocks selection clocks history).2 position = history.2 position := by
  simp only [restoreClocks, dite_eq_right unselected]

theorem restoreClocks_phaseProjection (selection : Finset (Fin count))
    (clocks : selection → ℝ) (history : Definition73GrowingHistoryPrefix d M count) :
    definition73GrowingHistoryPhaseProjection count (restoreClocks selection clocks history) =
      definition73GrowingHistoryPhaseProjection count history := rfl

theorem restoreClocks_empty (clocks : (∅ : Finset (Fin count)) → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    restoreClocks ∅ clocks history = history := by
  apply Prod.ext
  · rfl
  · funext position
    exact restoreClocks_unselected ∅ clocks history position (by simp)

/-- Selecting every visited atom still retains the literal phase pairs. -/
theorem restoreClocks_univ (clocks : ↥(Finset.univ : Finset (Fin count)) → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    restoreClocks Finset.univ clocks history =
      (history.1, fun position =>
        ((history.2 position).1, clocks ⟨position, by simp⟩)) := by
  apply Prod.ext
  · rfl
  · funext position
    simp only [restoreClocks, dite_eq_left (Finset.mem_univ position)]

/-- The precise old selected indices in the next growing-history carrier. -/
def selectedSucc (selection : Finset (Fin count)) : Finset (Fin (count + 1)) :=
  selection.map Fin.castSuccEmb

theorem mem_selectedSucc_castSucc (selection : Finset (Fin count)) (position : Fin count) :
    position.castSucc ∈ selectedSucc selection ↔ position ∈ selection := by
  simp [selectedSucc, Finset.mem_map, Fin.castSuccEmb_apply]

theorem not_mem_selectedSucc_last (selection : Finset (Fin count)) :
    Fin.last count ∉ selectedSucc selection := by
  simp [selectedSucc, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_ne_last]

/-- Literal selected-prefix injection; its value is the actual castSucc. -/
def selectedSuccIndex (selection : Finset (Fin count)) (position : selection) :
    selectedSucc selection :=
  ⟨position.val.castSucc, (mem_selectedSucc_castSucc selection position.val).2 position.property⟩

/-- Exact bijection, not a replacement of the selected clock carrier. -/
def selectedSuccEquiv (selection : Finset (Fin count)) : selection ≃ selectedSucc selection :=
  Equiv.ofBijective (selectedSuccIndex selection) (by
    constructor
    · intro first second same
      apply Subtype.ext
      exact Fin.castSucc_injective count (congrArg Subtype.val same)
    · intro position
      have selected : position.val ∈ selection.map Fin.castSuccEmb := position.property
      obtain ⟨earlier, selected, same⟩ := Finset.mem_map.mp selected
      refine ⟨⟨earlier, selected⟩, ?_⟩
      apply Subtype.ext
      exact same)

theorem selectedSuccEquiv_apply (selection : Finset (Fin count)) (position : selection) :
    (selectedSuccEquiv selection position).val = position.val.castSucc := rfl

/-- Transport only the clock labels, through the proved literal subtype bijection. -/
def succClocks (selection : Finset (Fin count)) (clocks : selection → ℝ) :
    selectedSucc selection → ℝ :=
  fun position => clocks ((selectedSuccEquiv selection).symm position)

theorem measurable_succClocks (selection : Finset (Fin count)) :
    Measurable (succClocks selection) := by
  apply Measurable.of_eval
  intro position
  exact measurable_pi_apply ((selectedSuccEquiv selection).symm position)

theorem succClocks_apply (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (position : selection) :
    succClocks selection clocks (selectedSuccEquiv selection position) = clocks position := by
  exact congrArg clocks ((selectedSuccEquiv selection).symm_apply_apply position)

/-- Restoring the old selected clocks commutes with genuine full-output append. -/
theorem restoreClocks_append (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    restoreClocks (selectedSucc selection) (succClocks selection clocks)
        (definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend count (restoreClocks selection clocks history, output) := by
  apply Prod.ext
  · rfl
  · funext position
    refine Fin.lastCases ?_ (fun earlier => ?_) position
    · simp only [restoreClocks, definition73GrowingHistoryAppend, Fin.snoc_last,
        dite_eq_right (not_mem_selectedSucc_last selection)]
    · simp only [restoreClocks, definition73GrowingHistoryAppend, Fin.snoc_castSucc]
      apply Prod.ext
      · rfl
      · by_cases selected : earlier ∈ selection
        · have hselected := (mem_selectedSucc_castSucc selection earlier).2 selected
          rw [dite_eq_left hselected, dite_eq_left selected]
          exact succClocks_apply selection clocks ⟨earlier, selected⟩
        · rw [dite_eq_right (fun h => selected ((mem_selectedSucc_castSucc selection earlier).1 h)),
            dite_eq_right selected]

/-- Extend a selected clock tuple by an explicit real at the inserted
original index; an existing value at that same index is deliberately replaced. -/
def insertClocks (selection : Finset (Fin count)) (index : Fin count)
    (clocks : selection → ℝ) (time : ℝ) : ↥(insert index selection) → ℝ :=
  fun position => if same : position.val = index then time
    else clocks ⟨position.val, (Finset.mem_insert.mp position.property).resolve_left same⟩

theorem measurable_insertClocks (selection : Finset (Fin count)) (index : Fin count) :
    Measurable (fun point : (selection → ℝ) × ℝ =>
      insertClocks selection index point.1 point.2) := by
  apply Measurable.of_eval
  intro position
  unfold insertClocks
  by_cases same : position.val = index
  · simp only [dite_eq_left same]
    fun_prop
  · simp only [dite_eq_right same]
    fun_prop

theorem insertClocks_at (selection : Finset (Fin count)) (index : Fin count)
    (clocks : selection → ℝ) (time : ℝ) :
    insertClocks selection index clocks time ⟨index, Finset.mem_insert_self index selection⟩ =
      time := by
  simp [insertClocks]

theorem insertClocks_old (selection : Finset (Fin count)) (index : Fin count)
    (clocks : selection → ℝ) (time : ℝ) (position : selection)
    (different : position.val ≠ index) :
    insertClocks selection index clocks time
        ⟨position.val, Finset.mem_insert_of_mem position.property⟩ = clocks position := by
  simp only [insertClocks, dite_eq_right different]

/-- Finite insertion is exactly the existing single-clock replacement
after old restoration, retaining the full original history and all phases. -/
theorem restoreClocks_insert (selection : Finset (Fin count)) (index : Fin count)
    (clocks : selection → ℝ) (time : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    restoreClocks (insert index selection) (insertClocks selection index clocks time) history =
      pastClockReplace index time (restoreClocks selection clocks history) := by
  apply Prod.ext
  · rfl
  · funext position
    apply Prod.ext
    · rfl
    · by_cases same : position = index
      · subst position
        simp [restoreClocks, insertClocks, pastClockReplace]
      · by_cases selected : position ∈ selection
        · have inserted : position ∈ insert index selection := Finset.mem_insert_of_mem selected
          simp only [restoreClocks, dite_eq_left inserted, insertClocks, dite_eq_right same,
            pastClockReplace, ite_eq_right same, dite_eq_left selected]
        · have unselected : position ∉ insert index selection := by
            simpa only [Finset.mem_insert, not_or] using And.intro same selected
          simp only [restoreClocks, dite_eq_right unselected, pastClockReplace, ite_eq_right same,
            dite_eq_right selected]

/-- Exact finite-induction append square: old selected clocks plus the
new last clock, on literal Fin indices, with the SAME ordered output pair. -/
theorem restoreClocks_append_insert_last (selection : Finset (Fin count))
    (clocks : selection → ℝ) (time : ℝ)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    restoreClocks (insert (Fin.last count) (selectedSucc selection))
        (insertClocks (selectedSucc selection) (Fin.last count)
          (succClocks selection clocks) time)
        (definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend count
        (restoreClocks selection clocks history, (output.1, time)) := by
  rw [restoreClocks_insert, restoreClocks_append, pastClockReplace_append_last]

end

end Boltzmann.Molecule.SelectedClockRestoration
