module

public import Boltzmann.Molecule.Definition73TwoLinePhaseCoordinates

/-!
# One actual line and all original spectator coordinates

This chart separates one named original line from the literal complementary
subtype of all other original lines. The active singleton is reindexed by
Unit and packed by the proved unique-index finite-product formula. The
resulting ordinary native-volume identity has exactly scalar one.

The inverse assembles the selected phase and every original spectator
phase without choosing a second line or assuming a nonempty complement.
Arbitrary dimension, including zero, and a singleton line carrier are
allowed. An empty line carrier simply has no selected line to supply.

The SAME measurable nonnegative test can depend on the entire assembled
configuration; no test factorization or independence premise is needed.
This is reference-volume coordinate splitting, NOT an assertion that a
singular history/contact measure has independent phases or a normalized
fiber. Actual anchored kernels and global cut gluing are separate steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SingleLineNativeSplit

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private def singleLineIndexEquiv (selected : M.Line) :
    Unit ≃ {line : M.Line // line = selected} where
  toFun _ := ⟨selected, rfl⟩
  invFun _ := ()
  left_inv := by intro index; cases index; rfl
  right_inv := by
    intro line
    apply Subtype.ext
    exact line.property.symm

/-- The selected original phase and the unchanged phase function on the
literal complementary original line subtype. -/
def singleLinePhaseMeasurableEquiv (selected : M.Line) :
    Definition73LinePhaseConfiguration d M ≃ᵐ
      PhasePoint d × ({line : M.Line // line ≠ selected} → PhasePoint d) :=
  (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : M.Line => PhasePoint d) (fun line => line = selected)).trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.piCongrLeft
        (fun _ : {line : M.Line // line = selected} => PhasePoint d)
        (singleLineIndexEquiv selected)).symm.trans
          (MeasurableEquiv.funUnique Unit (PhasePoint d)))
      (MeasurableEquiv.refl ({line : M.Line // line ≠ selected} → PhasePoint d)))

/-- Every forward coordinate is a literal original line reader. -/
theorem singleLinePhaseMeasurableEquiv_apply (selected : M.Line)
    (phases : Definition73LinePhaseConfiguration d M) :
    singleLinePhaseMeasurableEquiv selected phases =
      (phases selected, fun line => phases line.1) := rfl

/-- Assemble the SAME selected line and every original spectator phase.
No absent coordinate is filled from a default configuration. -/
def assembleLinePhase (selected : M.Line) (phase : PhasePoint d)
    (spectators : {line : M.Line // line ≠ selected} → PhasePoint d) :
    Definition73LinePhaseConfiguration d M :=
  (singleLinePhaseMeasurableEquiv selected).symm (phase, spectators)

theorem measurable_assembleLinePhase (selected : M.Line) :
    Measurable (fun coordinates : PhasePoint d ×
        ({line : M.Line // line ≠ selected} → PhasePoint d) =>
      assembleLinePhase selected coordinates.1 coordinates.2) :=
  (singleLinePhaseMeasurableEquiv selected).symm.measurable

/-- The assembled selected coordinate is exactly the supplied phase. -/
theorem assembleLinePhase_selected (selected : M.Line) (phase : PhasePoint d)
    (spectators : {line : M.Line // line ≠ selected} → PhasePoint d) :
    assembleLinePhase selected phase spectators selected = phase := by
  have readers := (singleLinePhaseMeasurableEquiv (d := d) selected).apply_symm_apply
    (phase, spectators)
  rw [singleLinePhaseMeasurableEquiv_apply] at readers
  exact congrArg Prod.fst readers

/-- Every complementary original line is read from its own supplied
spectator coordinate, including atom-free original lines. -/
theorem assembleLinePhase_spectator (selected : M.Line) (phase : PhasePoint d)
    (spectators : {line : M.Line // line ≠ selected} → PhasePoint d)
    (line : {line : M.Line // line ≠ selected}) :
    assembleLinePhase selected phase spectators line.1 = spectators line := by
  have readers := (singleLinePhaseMeasurableEquiv (d := d) selected).apply_symm_apply
    (phase, spectators)
  rw [singleLinePhaseMeasurableEquiv_apply] at readers
  exact congrFun (congrArg Prod.snd readers) line

/-- The complete coordinate-by-coordinate assembly formula, with the
original selected line identity and literal complementary subtype. -/
theorem assembleLinePhase_apply (selected : M.Line) (phase : PhasePoint d)
    (spectators : {line : M.Line // line ≠ selected} → PhasePoint d) (line : M.Line) :
    assembleLinePhase selected phase spectators line =
      if same : line = selected then phase else spectators ⟨line, same⟩ := by
  by_cases same : line = selected
  · subst line
    rw [dite_eq_left (Eq.refl selected)]
    exact assembleLinePhase_selected selected phase spectators
  · simpa only [dite_eq_right same] using
      assembleLinePhase_spectator selected phase spectators ⟨line, same⟩

/-- Reading and assembling gives back the entire original configuration,
not merely the selected phase or an almost-everywhere equivalence class. -/
theorem assembleLinePhase_readback (selected : M.Line)
    (phases : Definition73LinePhaseConfiguration d M) :
    assembleLinePhase selected (phases selected)
      (fun line : {line : M.Line // line ≠ selected} => phases line.1) = phases := by
  have inverse := (singleLinePhaseMeasurableEquiv (d := d) selected).symm_apply_apply phases
  rw [singleLinePhaseMeasurableEquiv_apply] at inverse
  exact inverse

/-- Exact native reference-volume factorization into the selected phase
volume and the original complementary finite-product phase volume. -/
theorem measurePreserving_singleLinePhaseMeasurableEquiv (selected : M.Line) :
    MeasurePreserving (singleLinePhaseMeasurableEquiv (d := d) selected)
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      ((volume : Measure (PhasePoint d)).prod
        (volume : Measure ({line : M.Line // line ≠ selected} → PhasePoint d))) := by
  letI : Fintype {line : M.Line // line = selected} :=
    Subtype.fintype (fun line : M.Line => line = selected)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line = selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line ≠ selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := volume_preserving_piEquivPiSubtypeProd
    (fun _ : M.Line => PhasePoint d) (fun line => line = selected)
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : {line : M.Line // line = selected} => PhasePoint d)
    (singleLineIndexEquiv selected)).symm _
  have pack := (volume_preserving_funUnique Unit (PhasePoint d)).comp reindex
  exact (pack.prod (MeasurePreserving.id (volume : Measure
    ({line : M.Line // line ≠ selected} → PhasePoint d)))).comp split

/-- The inverse assembly preserves the SAME native product volume. -/
theorem measurePreserving_assembleLinePhase (selected : M.Line) :
    MeasurePreserving (fun coordinates : PhasePoint d ×
        ({line : M.Line // line ≠ selected} → PhasePoint d) =>
      assembleLinePhase selected coordinates.1 coordinates.2)
      ((volume : Measure (PhasePoint d)).prod
        (volume : Measure ({line : M.Line // line ≠ selected} → PhasePoint d)))
      (volume : Measure (Definition73LinePhaseConfiguration d M)) :=
  (measurePreserving_singleLinePhaseMeasurableEquiv (d := d) selected).symm
    (singleLinePhaseMeasurableEquiv selected)

/-- SAME arbitrary measurable nonnegative test of the WHOLE original
configuration, with no product-test or independence restriction. -/
theorem lintegral_nativeLines_eq_selected_spectators (selected : M.Line)
    {Q : Definition73LinePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂(volume : Measure (Definition73LinePhaseConfiguration d M))) =
      ∫⁻ phase : PhasePoint d,
        ∫⁻ spectators : ({line : M.Line // line ≠ selected} → PhasePoint d),
          Q (assembleLinePhase selected phase spectators) := by
  letI : SigmaFinite (volume : Measure
      ({line : M.Line // line ≠ selected} → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have htest := hQ.comp (measurable_assembleLinePhase (d := d) selected)
  calc
    _ = ∫⁻ coordinates, Q (assembleLinePhase selected coordinates.1 coordinates.2)
        ∂(volume : Measure (PhasePoint d)).prod
          (volume : Measure ({line : M.Line // line ≠ selected} → PhasePoint d)) :=
      ((measurePreserving_assembleLinePhase selected).lintegral_comp hQ).symm
    _ = _ := lintegral_prod _ htest.aemeasurable

end

end Boltzmann.Molecule.SingleLineNativeSplit
