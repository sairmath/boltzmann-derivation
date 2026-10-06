module

public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# Uniform transfer from original bottom volume to physical initial coordinates

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24, Definition 7.3 and Proposition 7.5, printed pages
27--28, 32--33 and 64--67. The existing genuine line/bottom and
normalized-label charts preserve ordinary product phase volume. Their
inverse, followed by inverse free transport at a FIXED real clock origin,
is the exact physical-initial-to-absolute-bottom coordinate map.

The clock map is proved volume preserving directly for the SAME ordinary
bottom Pi enumeration used in the statement; no different finite-volume
instance or singular conditional measure is substituted. Every original
bottom end, including empty ends, is retained.

There are only finitely many normalized line labelings. An arbitrary
ordinary-bottom AE predicate therefore holds at almost every physical
initial configuration for ALL these clocked charts simultaneously.
The exceptional initial set precedes the labeling choice; no measurability
of a state-dependent labeling, existential projection, or reduction
selection is needed. No trajectory or associated reduction is assumed.
This is a genuine reference-coordinate theorem, not a prescribed-flow
identity, a printed input-sign correction or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The existing exact bottom/normalized-label chart preserves ordinary
ALL-bottom phase volume and ordinary normalized configuration volume. -/
theorem measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    (hends : M.LineEndWellFormed) (labels : NormalizedLineLabeling M) :
    MeasurePreserving
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv hends labels d)
      volume volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : Fin M.lineCount ↦ PhasePoint d) labels).comp
      (measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv hends d)

/-- Inverse relabeling followed by the literal negative-origin free
transport preserves the same original bottom reference volume. -/
theorem measurePreserving_definition73PhysicalInitialBottom
    (hends : M.LineEndWellFormed) (labels : NormalizedLineLabeling M) (origin : ℝ) :
    MeasurePreserving
      (fun initial : Configuration d M.lineCount ↦
        definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            hends labels d).symm initial))
      volume (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  have clock : MeasurePreserving
      (definition73BottomClockOriginMeasurableEquiv (d := d) (M := M) origin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) volume :=
    volume_preserving_pi fun _ : M.BottomEnd ↦ Kinetic.measurePreserving_freeTransport (-origin)
  exact clock.comp
    ((measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) hends labels).symm
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv hends labels d))

/-- One initial-volume exceptional set works for ALL normalized labelings.
The arbitrary supplied bottom AE predicate need not be Borel measurable. -/
theorem ae_definition73PhysicalInitial_allNormalizedBottom_coordinates
    (hends : M.LineEndWellFormed) (origin : ℝ)
    {predicate : Definition73BottomEndPhaseConfiguration d M → Prop}
    (almostEverywhere : ∀ᵐ bottom ∂volume, predicate bottom) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ labels : NormalizedLineLabeling M,
        predicate (definition73BottomClockOriginMeasurableEquiv origin
          ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
            hends labels d).symm initial)) := by
  have each (labels : NormalizedLineLabeling M) :=
    (measurePreserving_definition73PhysicalInitialBottom (d := d) hends labels origin).quasiMeasurePreserving.ae
      almostEverywhere
  exact ae_all_iff.mpr each

end

end Boltzmann.Molecule
