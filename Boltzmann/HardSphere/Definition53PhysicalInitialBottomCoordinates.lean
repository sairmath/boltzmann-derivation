module

public import Boltzmann.HardSphere.InteractionIndicators
public import Boltzmann.Molecule.AssociatedReductionInitialBottomPhases
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates

/-!
# Actual Definition-5.3 physical initial and absolute bottom coordinates

The chart uses a supplied one-layer C-molecule's ORIGINAL physical subset,
its actual line labeling and its own line/bottom equivalence. Every original
bottom end is retained. A fixed real origin applies inverse free transport
to each bottom phase, preserving the ordinary product volume.

For an actual Definition-5.3 reduction witness, particle-line agreement and
the initial condition of the actual partial dynamics identify the complete
absolute-clock bottom tuple with this chart. Membership of zero in the
bottom piece is the existing proved associated-reduction theorem, not an
additional assumption. The origin is the existing real clock origin from
the unchanged molecule layer metadata and width.

This does not replace the pair-composed trajectory by a union trajectory,
reverse the clock-transport sign, identify the separate printed input-sign
formula, select a reduction measurably, or assert an almost-everywhere event.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory
open scoped NNReal

noncomputable section

/-- Original physical subset phases, reindexed by the actual line/bottom
bijection and transported by the literal negative fixed clock origin. -/
def definition53PhysicalInitialBottomMeasurableEquiv
    (d : ℕ) {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) (origin : ℝ) :
    Definition51PartialConfiguration d M.particleSet ≃ᵐ
      Definition73BottomEndPhaseConfiguration d M.data.incidence :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : M.data.incidence.BottomEnd => Boltzmann.PhasePoint d)
    (M.lineLabelEquiv.symm.trans M.wellFormed.lineEndWellFormed.lineEquivBottomEnd)).trans
      (definition73BottomClockOriginMeasurableEquiv origin)

/-- The bottom of each ORIGINAL line reads its actual physical label,
with inverse free transport by the same supplied origin. -/
theorem definition53PhysicalInitialBottomMeasurableEquiv_bottomEndOf
    {d N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) (origin : ℝ)
    (initial : Definition51PartialConfiguration d M.particleSet)
    (line : M.data.incidence.Line) :
    definition53PhysicalInitialBottomMeasurableEquiv d M origin initial
        (M.wellFormed.lineEndWellFormed.bottomEndOf line) =
      Kinetic.freeTransport (-origin) (initial (M.lineLabelEquiv line)) := by
  let labels :=
    M.lineLabelEquiv.symm.trans M.wellFormed.lineEndWellFormed.lineEquivBottomEnd
  have hlabel : labels (M.lineLabelEquiv line) =
      M.wellFormed.lineEndWellFormed.bottomEndOf line := by
    change M.wellFormed.lineEndWellFormed.lineEquivBottomEnd
      (M.lineLabelEquiv.symm (M.lineLabelEquiv line)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hread := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : M.data.incidence.BottomEnd => Boltzmann.PhasePoint d)
    labels initial (M.lineLabelEquiv line)
  rw [hlabel] at hread
  exact congrArg (Kinetic.freeTransport (-origin)) hread

/-- The physical-subset chart preserves its exact original product phase
volume and the complete original bottom product volume. -/
theorem measurePreserving_definition53PhysicalInitialBottomMeasurableEquiv
    (d : ℕ) {N ell : ℕ} (M : Definition53OneLayerCMolecule N ell) (origin : ℝ) :
    MeasurePreserving (definition53PhysicalInitialBottomMeasurableEquiv d M origin)
      (volume : Measure (Definition51PartialConfiguration d M.particleSet))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M.data.incidence)) := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : M.data.incidence.BottomEnd => Boltzmann.PhasePoint d)
    (M.lineLabelEquiv.symm.trans M.wellFormed.lineEndWellFormed.lineEquivBottomEnd)
  have clock : MeasurePreserving
      (definition73BottomClockOriginMeasurableEquiv
        (d := d) (M := M.data.incidence) origin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M.data.incidence))
      volume :=
    volume_preserving_pi fun _ : M.data.incidence.BottomEnd =>
      Kinetic.measurePreserving_freeTransport (-origin)
  exact clock.comp reindex

/-- The zero value on a molecule's canonical line coordinate is its literal
original physical initial phase, by the actual partial certificate's initial law. -/
theorem definition53MoleculePartialTrajectory_zero_line
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition53OneLayerCMolecule N ell)
    (z0 : Definition51FullConfiguration d N) (line : M.data.incidence.Line) :
    definition53MoleculePartialTrajectory truncated M z0 0 (Identity.equivFin line) =
      z0 (M.particleLabel line) := by
  rw [definition53MoleculePartialTrajectory_zero]
  change definition51SubsetConfigurationEquiv d M.particleSet
      (definition51RestrictConfiguration M.particleSet z0)
      (M.lineToSubsetIndexEquiv (Identity.equivFin line)) = _
  simp only [Definition53OneLayerCMolecule.lineToSubsetIndexEquiv,
    Equiv.trans_apply, Equiv.symm_apply_apply]
  change definition51RestrictConfiguration M.particleSet z0
      ((Fintype.equivFin (Definition51SubsetLabel M.particleSet)).symm
        ((Fintype.equivFin (Definition51SubsetLabel M.particleSet))
          (M.lineLabelEquiv line))) = _
  rw [Equiv.symm_apply_apply]
  rfl

namespace Definition53MoleculeReductionWitness

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition53OneLayerCMolecule N ell}
    {z0 : Definition51FullConfiguration d N}
    (witness : Definition53MoleculeReductionWitness truncated M z0)

/-- The actual reduction-induced particle is the molecule's canonical
line coordinate, derived from the EXISTING particle-line agreement field. -/
theorem lineParticle_eq (line : M.data.incidence.Line) :
    witness.reduction.lineParticle line = Identity.equivFin line := by
  have hparticle := witness.particleLines
    (M.wellFormed.lineEndWellFormed.bottomEndOf line).1
  change witness.reduction.lineParticle line =
    M.edgeParticle (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 at hparticle
  simpa only [Definition53OneLayerCMolecule.edgeParticle,
    M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] using hparticle

/-- The origin used below is fixed by the original molecule and width,
independently of any reduction witness choices. -/
theorem realClockOrigin_eq_source :
    witness.reduction.realClockOrigin =
      ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ) := rfl

/-- The actual absolute phase at the bottom of each original line agrees
with the physical-initial chart at THIS reduction's original real origin. -/
theorem absoluteClockEdgePhase_bottomEndOf_eq_physicalInitialBottom
    (line : M.data.incidence.Line) :
    witness.reduction.absoluteClockEdgePhase
        (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 =
      definition53PhysicalInitialBottomMeasurableEquiv d M witness.reduction.realClockOrigin
        (definition51RestrictConfiguration M.particleSet z0)
        (M.wellFormed.lineEndWellFormed.bottomEndOf line) := by
  rw [definition53PhysicalInitialBottomMeasurableEquiv_bottomEndOf]
  change witness.reduction.absoluteClockEdgePhase
      (witness.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1 = _
  rw [witness.reduction.absoluteClockEdgePhase_bottomEndOf_eq_initial,
    witness.lineParticle_eq]
  exact congrArg (Kinetic.freeTransport (-witness.reduction.realClockOrigin))
    (definition53MoleculePartialTrajectory_zero_line truncated M z0 line)

/-- The COMPLETE original bottom tuple of actual absolute-clock edge phases
is the measure-preserving chart of the literal physical initial restriction.
No bottom-alignment or separate label-coherence premise remains. -/
theorem absoluteClockBottomPhases_eq_physicalInitialBottom :
    definition73BottomEndPhaseRestriction witness.reduction.absoluteClockEdgePhase =
      definition53PhysicalInitialBottomMeasurableEquiv d M witness.reduction.realClockOrigin
        (definition51RestrictConfiguration M.particleSet z0) := by
  funext bottom
  obtain ⟨line, hline⟩ := M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.surjective bottom
  change M.wellFormed.lineEndWellFormed.bottomEndOf line = bottom at hline
  rw [← hline]
  exact witness.absoluteClockEdgePhase_bottomEndOf_eq_physicalInitialBottom line

end Definition53MoleculeReductionWitness

end

end Boltzmann.HardSphere
