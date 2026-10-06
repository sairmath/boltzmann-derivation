module

public import Boltzmann.Molecule.Definition814TerminalOutputComplementTop

/-!
# Native top volume on the actual terminal cut outputs

The original complementary-top tuple splits into the COMPLETE actual free
and fixed outputs' complementary-top tuples. The index equivalences use
literal inherited tops and the proved terminal all-C endpoint classification.

The coefficient is one; empty coordinate carriers and arbitrary dimensions
are retained. Tonelli applies to an arbitrary joint extended-nonnegative
test, with the actual free output outside and the actual fixed output inside.
This concerns native top volume only, not a singular contact/source measure
or the full cut-measure identity. No original fixed-top-only condition is
needed for this native complementary-coordinate result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalOutputTopVolume

open Classical MeasureTheory
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

/-- The free predicate and its Boolean allocation fiber have the same
literal original complementary line, with no relabeling choice. -/
def freeAllocatedOriginalComplementEquiv :
    FreeOriginalComplementTop data wellFormed selection ≃
      AllocatedOriginalComplementTop data wellFormed selection true where
  toFun line := ⟨line.val, decide_eq_true line.property⟩
  invFun line := ⟨line.val, of_decide_eq_true line.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The fixed predicate is exactly the false Boolean allocation fiber,
not the predicate that the inherited top itself is a fixed edge. -/
def fixedAllocatedOriginalComplementEquiv :
    FixedOriginalComplementTop data wellFormed selection ≃
      AllocatedOriginalComplementTop data wellFormed selection false where
  toFun line := ⟨line.val, decide_eq_false line.property⟩
  invFun line := ⟨line.val, of_decide_eq_false line.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

variable (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)

local notation "hp" => wellFormed.linePathWellFormed
local notation "chosen" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed chosen false)

/-- Literal actual free-output line identity, including every inherited
original empty line. Surjectivity is the proved endpoint classification. -/
def terminalFreeComplementLineEquiv :
    FreeOriginalComplementTop data wellFormed chosen ≃
      ComplementTopLine freePath :=
  (freeAllocatedOriginalComplementEquiv data wellFormed chosen).trans
    (terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC true)

/-- Literal actual fixed-output complementary-line identity. The new
fixed tops are absent because they are fixed, as proved from all-C geometry. -/
def terminalFixedComplementLineEquiv :
    FixedOriginalComplementTop data wellFormed chosen ≃
      ComplementTopLine fixedPath :=
  (fixedAllocatedOriginalComplementEquiv data wellFormed chosen).trans
    (terminalOutputComplementLineEquiv data wellFormed schedule last hlast allC false)

/-- This coordinate equivalence lands on the actual output carriers,
not merely on the original tuple's two allocated subtypes. -/
def terminalOutputComplementTopSplit (d : ℕ) :
    ComplementTopPhase d hp ≃ᵐ
      (ComplementTopPhase d freePath × ComplementTopPhase d fixedPath) :=
  (nativeComplementTopSplit data wellFormed chosen d).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
        (terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC))
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine fixedPath => PhasePoint d)
        (terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC)))

variable {d : ℕ}

/-- At the literal inherited free top, the phase is the SAME original
complementary phase; no owner phase or anchor is substituted. -/
theorem terminalOutputComplementTopSplit_free
    (phases : ComplementTopPhase d hp)
    (line : FreeOriginalComplementTop data wellFormed chosen) :
    (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases).1
        (inheritedOutputComplementLine data wellFormed chosen true
          ⟨line.val, decide_eq_true line.property⟩) = phases line.val := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    (terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC)
    (fun index : FreeOriginalComplementTop data wellFormed chosen => phases index.val)
    (terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC line) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC) _ line

/-- The fixed output's complementary phase has the same literal
inherited original-top readback. Supplied fixed phases are not integrated. -/
theorem terminalOutputComplementTopSplit_fixed
    (phases : ComplementTopPhase d hp)
    (line : FixedOriginalComplementTop data wellFormed chosen) :
    (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases).2
        (inheritedOutputComplementLine data wellFormed chosen false
          ⟨line.val, decide_eq_false line.property⟩) = phases line.val := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine fixedPath => PhasePoint d)
    (terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC)
    (fun index : FixedOriginalComplementTop data wellFormed chosen => phases index.val)
    (terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC line) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC) _ line

/-- Every actual free complementary coordinate is covered by the
derived equivalence, so the concrete readback is complete. -/
theorem terminalOutputComplementTopSplit_free_at_output
    (phases : ComplementTopPhase d hp) (line : ComplementTopLine freePath) :
    (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases).1
        line = phases
      ((terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC).symm line).val := by
  have readback := terminalOutputComplementTopSplit_free data wellFormed schedule last hlast allC
    phases ((terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC).symm line)
  change (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases).1
      ((terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC)
        ((terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC).symm line)) = _
    at readback
  simpa only [Equiv.apply_symm_apply] using readback

/-- Every actual fixed-output complementary coordinate is covered;
there are no additional independent copied-top coordinates. -/
theorem terminalOutputComplementTopSplit_fixed_at_output
    (phases : ComplementTopPhase d hp) (line : ComplementTopLine fixedPath) :
    (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases).2
        line = phases
      ((terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC).symm line).val := by
  have readback := terminalOutputComplementTopSplit_fixed data wellFormed schedule last hlast allC
    phases ((terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC).symm line)
  change (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases).2
      ((terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC)
        ((terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC).symm line)) = _
    at readback
  simpa only [Equiv.apply_symm_apply] using readback

/-- Reconstruction at an original allocated-free top is evaluated on
its actual output top, not an arbitrary equal-cardinality coordinate. -/
theorem terminalOutputComplementTopSplit_symm_free
    (free : ComplementTopPhase d freePath) (fixed : ComplementTopPhase d fixedPath)
    (line : FreeOriginalComplementTop data wellFormed chosen) :
    (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d).symm
        (free, fixed) line.val =
      free (inheritedOutputComplementLine data wellFormed chosen true
        ⟨line.val, decide_eq_true line.property⟩) := by
  have readback := terminalOutputComplementTopSplit_free data wellFormed schedule last hlast allC
    ((terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d).symm
      (free, fixed)) line
  rw [MeasurableEquiv.apply_symm_apply] at readback
  exact readback.symm

/-- Reconstruction at an original allocated-fixed top retains the
actual inherited output-top phase with no additional integration. -/
theorem terminalOutputComplementTopSplit_symm_fixed
    (free : ComplementTopPhase d freePath) (fixed : ComplementTopPhase d fixedPath)
    (line : FixedOriginalComplementTop data wellFormed chosen) :
    (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d).symm
        (free, fixed) line.val =
      fixed (inheritedOutputComplementLine data wellFormed chosen false
        ⟨line.val, decide_eq_false line.property⟩) := by
  have readback := terminalOutputComplementTopSplit_fixed data wellFormed schedule last hlast allC
    ((terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d).symm
      (free, fixed)) line
  rw [MeasurableEquiv.apply_symm_apply] at readback
  exact readback.symm

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Exact scalar-one native volume on the complete actual output
complementary-top carriers, including empty coordinate blocks. -/
theorem measurePreserving_terminalOutputComplementTopSplit (d : ℕ) :
    MeasurePreserving (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d)
      (volume : Measure (ComplementTopPhase d hp))
      ((volume : Measure (ComplementTopPhase d freePath)).prod
        (volume : Measure (ComplementTopPhase d fixedPath))) := by
  have free := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    (terminalFreeComplementLineEquiv data wellFormed schedule last hlast allC)
  have fixed := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine fixedPath => PhasePoint d)
    (terminalFixedComplementLineEquiv data wellFormed schedule last hlast allC)
  exact (free.prod fixed).comp
    (measurePreserving_nativeComplementTopSplit data wellFormed chosen d)

/-- Arbitrary JOINT extended-nonnegative test, with actual free output
outside and actual fixed output inside. No integrability or factorization
assumption is needed and infinite values are preserved. -/
theorem lintegral_terminalOutputComplementTopSplit
    {Q : (ComplementTopPhase d freePath × ComplementTopPhase d fixedPath) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ phases, Q (terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d phases)
      ∂(volume : Measure (ComplementTopPhase d hp))) =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂(volume : Measure (ComplementTopPhase d fixedPath))
        ∂(volume : Measure (ComplementTopPhase d freePath)) := by
  letI : SigmaFinite (volume : Measure (ComplementTopPhase d fixedPath)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  exact (measurePreserving_terminalOutputComplementTopSplit
    data wellFormed schedule last hlast allC d).lintegral_comp hQ
    |>.trans (lintegral_prod Q hQ.aemeasurable)

/-- Equivalent reconstruction form for an arbitrary original joint
test, with the same native volumes and the same free-outer order. -/
theorem lintegral_original_eq_terminalOutputComplementTopSplit
    {Q : ComplementTopPhase d hp → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂(volume : Measure (ComplementTopPhase d hp))) =
      ∫⁻ free, ∫⁻ fixed,
        Q ((terminalOutputComplementTopSplit data wellFormed schedule last hlast allC d).symm
          (free, fixed))
        ∂(volume : Measure (ComplementTopPhase d fixedPath))
        ∂(volume : Measure (ComplementTopPhase d freePath)) := by
  have transported := lintegral_terminalOutputComplementTopSplit
    data wellFormed schedule last hlast allC
    (hQ.comp (terminalOutputComplementTopSplit
      data wellFormed schedule last hlast allC d).symm.measurable)
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using transported

end

end Boltzmann.Molecule.TerminalOutputTopVolume
