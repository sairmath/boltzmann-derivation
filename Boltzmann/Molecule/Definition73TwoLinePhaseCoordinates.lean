module

public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Exact ordered two-line coordinates in ordinary all-line phase volume

Locked source: arXiv:2408.07818v3, Definitions 3.1(2) and 7.3(1),
Remark 7.4(1), printed pages 25--26, 64--65. Every original particle line
has its own phase coordinate, including lines with no atoms. Two actual
distinct lines determine an ORDERED pair of these coordinates; all other
original lines form the literal complementary subtype.

The chart and its inverse are genuine measurable equivalences. Its
ordinary volume formula follows from the finite subtype split, exact
active-index reindexing and Fin-2 product formula, with scalar one. The
two-coordinate update replaces precisely the displayed ordered pair and
keeps every complementary phase unchanged. The complement may be empty,
and the dimension is arbitrary. No molecule well-formedness, contact,
time, schedule or phase-alignment premise is needed.

This is a REFERENCE product-volume factorization, not independence or
absolute continuity of any actual live, history, frontier or contact
measure. It does not substitute this volume for a singular kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

private def twoLineIndexEquiv {M : RawIncidence}
    (first second : M.Line) (hne : first ≠ second) :
    Fin 2 ≃ {line : M.Line // line = first ∨ line = second} where
  toFun index := if index = 0 then ⟨first, Or.inl rfl⟩ else ⟨second, Or.inr rfl⟩
  invFun line := if line.1 = first then 0 else 1
  left_inv := by
    intro index
    fin_cases index <;> simp [hne.symm]
  right_inv := by
    rintro ⟨line, rfl | rfl⟩ <;> simp [hne.symm]

/-- The literal ordered pair of two distinct original line phases, together
with the unchanged phase function on every other original line. -/
def definition73TwoLinePhaseMeasurableEquiv {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second) :
    Definition73LinePhaseConfiguration d M ≃ᵐ
      (PhasePoint d × PhasePoint d) ×
        ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : M.Line ↦ PhasePoint d) (fun line ↦ line = first ∨ line = second)).trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.piCongrLeft
        (fun _ : {line : M.Line // line = first ∨ line = second} ↦ PhasePoint d)
        (twoLineIndexEquiv first second hne)).symm.trans
          (MeasurableEquiv.finTwoArrow : (Fin 2 → PhasePoint d) ≃ᵐ
            PhasePoint d × PhasePoint d))
      (MeasurableEquiv.refl
        ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d)))

/-- Exact forward readers, including the order of the two active lines. -/
theorem definition73TwoLinePhaseMeasurableEquiv_apply {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73TwoLinePhaseMeasurableEquiv first second hne phases =
      ((phases first, phases second), fun line ↦ phases line.1) := by
  change ((phases (twoLineIndexEquiv first second hne 0).1,
    phases (twoLineIndexEquiv first second hne 1).1),
      fun line : {line : M.Line // ¬ (line = first ∨ line = second)} ↦ phases line.1) = _
  simp [twoLineIndexEquiv]

/-- The inverse fills the first and second line in that order and reads
every remaining line from its literal complementary coordinate. -/
theorem definition73TwoLinePhaseMeasurableEquiv_symm_apply {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (coordinates : (PhasePoint d × PhasePoint d) ×
      ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d))
    (line : M.Line) :
    (definition73TwoLinePhaseMeasurableEquiv first second hne).symm coordinates line =
      if hfirst : line = first then coordinates.1.1
      else if hsecond : line = second then coordinates.1.2
      else coordinates.2 ⟨line, not_or_intro hfirst hsecond⟩ := by
  have readers := (definition73TwoLinePhaseMeasurableEquiv first second hne).apply_symm_apply
    coordinates
  rw [definition73TwoLinePhaseMeasurableEquiv_apply] at readers
  by_cases hfirst : line = first
  · subst line
    simpa using congrArg (fun p ↦ p.1.1) readers
  · by_cases hsecond : line = second
    · subst line
      simpa [hfirst] using congrArg (fun p ↦ p.1.2) readers
    · simpa only [dite_eq_right hfirst, dite_eq_right hsecond] using
        congrFun (congrArg Prod.snd readers) ⟨line, not_or_intro hfirst hsecond⟩

/-- Ordinary ALL-line phase volume factors into the ordered active
pair-phase volume and the exact complementary finite-product volume. -/
theorem measurePreserving_definition73TwoLinePhaseMeasurableEquiv
    {M : RawIncidence} {d : ℕ} (first second : M.Line) (hne : first ≠ second) :
    MeasurePreserving (definition73TwoLinePhaseMeasurableEquiv (d := d) first second hne)
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (PhasePoint d × PhasePoint d)).prod
        (volume : Measure
          ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line = first ∨ line = second} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : M.Line ↦ PhasePoint d) (fun line ↦ line = first ∨ line = second)
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : {line : M.Line // line = first ∨ line = second} ↦ PhasePoint d)
    (twoLineIndexEquiv first second hne)).symm _
  have pack := (volume_preserving_finTwoArrow (PhasePoint d)).comp reindex
  exact (pack.prod (MeasurePreserving.id (volume : Measure
    ({line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d)))).comp split

/-- Updating the two actual distinct line coordinates replaces exactly the
ordered pair in the chart and leaves ALL complementary lines unchanged. -/
theorem definition73TwoLinePhaseMeasurableEquiv_update {M : RawIncidence} {d : ℕ}
    (first second : M.Line) (hne : first ≠ second)
    (phases : Definition73LinePhaseConfiguration d M) (output : PhasePoint d × PhasePoint d) :
    definition73TwoLinePhaseMeasurableEquiv first second hne
        (Function.update (Function.update phases first output.1) second output.2) =
      (output, (definition73TwoLinePhaseMeasurableEquiv first second hne phases).2) := by
  rw [definition73TwoLinePhaseMeasurableEquiv_apply,
    definition73TwoLinePhaseMeasurableEquiv_apply]
  apply Prod.ext
  · apply Prod.ext <;> simp [hne]
  · funext line
    have hfirst : line.1 ≠ first := fun h ↦ line.2 (Or.inl h)
    have hsecond : line.1 ≠ second := fun h ↦ line.2 (Or.inr h)
    simp [hfirst, hsecond]

end

end Boltzmann.Molecule
