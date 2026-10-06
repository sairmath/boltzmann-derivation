module

public import Boltzmann.Molecule.Definition73RegularJointTopVolumeDomination
public import Boltzmann.Kinetic.FreeTransport

/-!
# Ordinary-volume domination after relabeling and clocking actual top phases

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.3 and 7.3,
with Remark 7.4(1), printed pages 26--27 and 64--65. The existing
measurable coordinate reindexing sends each normalized particle back to
its original line. Coordinatewise genuine free transport at ANY fixed
real time then preserves ordinary phase volume. No new chart or measure
is defined, and the literal labels.symm reader is proved from the actual
reindexing equivalence.

Applying this measure-preserving map to the proved original top-phase
image bound gives ordinary normalized-configuration volume domination
for the actual regular joint law restricted to ANY original state event.
Event measurability, input domination, independence, finite mass and
probability normalization are not assumed. All original lines and empty
ends remain, and the coordinate theorem also retains zero dimension and
empty line carriers.

The image consists of clocked virtual top phases. Its identification with
an actual trajectory at an endpoint requires the separate strict-domain
endpoint reader and is not asserted here. There is no prescribed-flow,
physical-indicator or printed input-sign identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- Relabeling ALL original line phases and free transporting each phase
through an arbitrary fixed real time preserves ordinary configuration volume. -/
theorem measurePreserving_definition73ClockedLineConfiguration
    {M : RawIncidence} {d : ℕ}
    (labels : NormalizedLineLabeling M) (time : ℝ) :
    MeasurePreserving
      (fun phases : Definition73LinePhaseConfiguration d M ↦
        fun particle ↦ Kinetic.freeTransport time (phases (labels.symm particle)))
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      (volume : Measure (Configuration d M.lineCount)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindexReader :
      (fun phases : Definition73LinePhaseConfiguration d M ↦
        fun particle ↦ phases (labels.symm particle)) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin M.lineCount ↦ PhasePoint d) labels := by
    funext phases particle
    obtain ⟨line, rfl⟩ := labels.surjective particle
    rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  have reindex : MeasurePreserving
      (fun phases : Definition73LinePhaseConfiguration d M ↦
        fun particle ↦ phases (labels.symm particle))
      (volume : Measure (Definition73LinePhaseConfiguration d M))
      (volume : Measure (Configuration d M.lineCount)) := by
    rw [reindexReader]
    exact volume_measurePreserving_piCongrLeft
      (fun _ : Fin M.lineCount ↦ PhasePoint d) labels
  have transport : MeasurePreserving
      (fun configuration : Configuration d M.lineCount ↦
        fun particle ↦ Kinetic.freeTransport time (configuration particle))
      (volume : Measure (Configuration d M.lineCount)) volume :=
    volume_preserving_pi fun _ : Fin M.lineCount ↦
      Kinetic.measurePreserving_freeTransport time
  exact transport.comp reindex

namespace RawIncidence.Definition73AtomLinearization

/-- The clocked, normalized actual top-phase image of the time-unrestricted
regular joint law, restricted to ANY original event, is below ordinary
configuration volume. The unclocked measure bound is derived, not supplied. -/
theorem definition73ScheduledRegularJointMeasure_restrict_map_clockedTop_le_volume
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (time : ℝ)
    (event : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    ((schedule.definition73ScheduledRegularJointMeasure (d := d)
      presentations epsilon).restrict event).map
        (fun state particle ↦ Kinetic.freeTransport time
          (state.1 (hpath.lineEnds.topEndOf (labels.symm particle)).1)) ≤
      (volume : Measure (Configuration d M.lineCount)) := by
  have clocked := measurePreserving_definition73ClockedLineConfiguration (d := d) labels time
  have topMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        fun line ↦ state.1 (hpath.lineEnds.topEndOf line).1) := by
    fun_prop
  have bound := Measure.map_mono
    (schedule.definition73ScheduledRegularJointMeasure_restrict_map_top_le_volume
      hpath presentations hd he event) clocked.measurable
  rw [Measure.map_map clocked.measurable topMeasurable, clocked.map_eq] at bound
  exact bound

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
