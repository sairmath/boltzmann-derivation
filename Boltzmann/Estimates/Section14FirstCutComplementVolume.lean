module

public import Boltzmann.Estimates.Section14FirstCutComplementLines

/-!
# Scalar-one native complement volume for the actual first mixed cut

Original complementary top volume splits into the true free-output
complement and the actual remainder's ALL-fixed complement. Literal
inherited-top identities determine both maps, including empty carriers.
This is the native chart consumed by the original 14.28 source exchange.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutComplementVolume

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open Section14FirstCutComplementLines
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection true)

/-- The SAME unpinned coordinate carrier used by the actual ALL-fixed source. -/
abbrev OtherPhase (d : ℕ) := OtherLine data wf schedule last → PhasePoint d

/-- Exact original-to-output chart, with actual free volume outside. -/
def firstCutComplementSplit (d : ℕ) : ComplementTopPhase d hp ≃ᵐ
    ComplementTopPhase d freePath × OtherPhase data wf schedule last d :=
  (nativeComplementTopSplit data wf selection d).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
        (freeComplementLineEquiv data wf schedule last hlast))
      (MeasurableEquiv.piCongrLeft (fun _ : OtherLine data wf schedule last => PhasePoint d)
        (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop)))

variable {d : ℕ}

/-- Every allocated-free inherited coordinate reads the original phase. -/
theorem first_cut_complement_free_readback
    (phases : ComplementTopPhase d hp) (line : FreeOriginalComplementTop data wf selection) :
    (firstCutComplementSplit data wf schedule last hlast fixedAreTop d phases).1
      (freeComplementLineEquiv data wf schedule last hlast line) = phases line.val := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    (freeComplementLineEquiv data wf schedule last hlast)
    (fun line : FreeOriginalComplementTop data wf selection => phases line.val)
    (freeComplementLineEquiv data wf schedule last hlast line) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (freeComplementLineEquiv data wf schedule last hlast) _ line

/-- Every actual unpinned remainder coordinate retains its original phase. -/
theorem first_cut_complement_remainder_readback
    (phases : ComplementTopPhase d hp) (line : FixedOriginalComplementTop data wf selection) :
    (firstCutComplementSplit data wf schedule last hlast fixedAreTop d phases).2
      (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop line) = phases line.val := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : OtherLine data wf schedule last => PhasePoint d)
    (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop)
    (fun line : FixedOriginalComplementTop data wf selection => phases line.val)
    (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop line) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop) _ line

private instance phase_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Coefficient-one volume on complete actual outputs, with no allC premise. -/
theorem measurePreserving_firstCutComplementSplit (d : ℕ) :
    MeasurePreserving (firstCutComplementSplit data wf schedule last hlast fixedAreTop d)
      (volume : Measure (ComplementTopPhase d hp))
      ((volume : Measure (ComplementTopPhase d freePath)).prod
        (volume : Measure (OtherPhase data wf schedule last d))) := by
  have free := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    (freeComplementLineEquiv data wf schedule last hlast)
  have other := volume_measurePreserving_piCongrLeft
    (fun _ : OtherLine data wf schedule last => PhasePoint d)
    (fixedComplementLineEquiv data wf schedule last hlast fixedAreTop)
  exact (free.prod other).comp (measurePreserving_nativeComplementTopSplit data wf selection d)

/-- Arbitrary original NN test, with actual free output outside and the
SAME actual ALL-fixed-complement volume inside. Infinite values are kept. -/
theorem original_complement_volume_eq_first_cut
    {Q : ComplementTopPhase d hp → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂(volume : Measure (ComplementTopPhase d hp))) =
      ∫⁻ free, ∫⁻ other,
        Q ((firstCutComplementSplit data wf schedule last hlast fixedAreTop d).symm (free, other))
        ∂(volume : Measure (OtherPhase data wf schedule last d))
        ∂(volume : Measure (ComplementTopPhase d freePath)) := by
  let split := firstCutComplementSplit data wf schedule last hlast fixedAreTop d
  letI : SigmaFinite (volume : Measure (OtherPhase data wf schedule last d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have transported := (measurePreserving_firstCutComplementSplit
    data wf schedule last hlast fixedAreTop d).lintegral_comp (hQ.comp split.symm.measurable)
  calc
    _ = ∫⁻ pair : ComplementTopPhase d freePath × OtherPhase data wf schedule last d,
        Q (split.symm pair)
        ∂((volume : Measure (ComplementTopPhase d freePath)).prod
          (volume : Measure (OtherPhase data wf schedule last d))) := by
      simpa only [split, Function.comp_def, MeasurableEquiv.symm_apply_apply] using transported
    _ = _ := lintegral_prod _ (hQ.comp split.symm.measurable).aemeasurable

end
end Boltzmann.Molecule.Section14FirstCutComplementVolume
