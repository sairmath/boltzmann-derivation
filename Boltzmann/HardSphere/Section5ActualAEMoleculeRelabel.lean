module

public import Boltzmann.HardSphere.Section5ActualAEPartialRelabel
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Actual molecule trajectories and events under physical relabeling

The original Definition 5.3 molecule action and restriction exchange law
are reused. The actual partial-flow theorem supplies covariance on one
full-initial conull set before all molecule presentations and all times.
Every field of the genuine molecule witness, including Footnote 7 and
the complete original reduction, is transported. No total realization,
event identity or covariance is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem actualMoleculeTrajectory_eq_partial
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (M : Definition53OneLayerCMolecule N ell)
    (initial : Definition51FullConfiguration d N) (time : ℝ≥0)
    (particle : Fin M.data.incidence.lineCount) :
    moleculePartialTrajectory hd positive Lambda Gamma M initial time particle =
      partialTrajectory hd positive Lambda Gamma M.particleSet
        (definition51RestrictConfiguration M.particleSet initial) time
        (M.lineLabelEquiv (Identity.equivFin.symm particle)) := rfl

/-- On ONE full-initial conull set, every original relabeled molecule
has exactly the original molecule trajectory at the pulled-back input.
The set precedes all ambient permutations, layers, molecules and times. -/
theorem ae_moleculePartialTrajectory_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (M : Definition53OneLayerCMolecule N ell),
        moleculePartialTrajectory hd positive Lambda Gamma
            (definition53RelabelOneLayerCMolecule sigma M) initial =
          moleculePartialTrajectory hd positive Lambda Gamma M
            (fun label => initial (sigma label)) := by
  rw [ae_all_iff]
  intro sigma
  have preserving : MeasurePreserving
      (fun initial : Definition51FullConfiguration d N => fun label => initial (sigma label))
      volume volume := by
    convert volume_measurePreserving_piCongrLeft
      (fun _ : Definition46ParticleLabel N => PhasePoint d) sigma.symm using 1
    funext initial label
    simpa only [Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply sigma.symm
        (β := fun _ : Definition46ParticleLabel N => PhasePoint d)
        initial (sigma label)).symm
  filter_upwards [preserving.quasiMeasurePreserving.ae
    (ae_allSubset_partialTrajectory_relabel hd positive Lambda Gamma)] with initial same
  intro ell M
  funext time particle
  rw [actualMoleculeTrajectory_eq_partial, actualMoleculeTrajectory_eq_partial]
  change partialTrajectory hd positive Lambda Gamma (M.particleSet.image sigma)
      (definition51RestrictConfiguration (M.particleSet.image sigma) initial) time
      ((definition51SubsetLabelRelabelEquiv sigma M.particleSet)
        (M.lineLabelEquiv (Identity.equivFin.symm particle))) =
    partialTrajectory hd positive Lambda Gamma M.particleSet
      (definition51RestrictConfiguration M.particleSet
        (fun label => initial (sigma label))) time
      (M.lineLabelEquiv (Identity.equivFin.symm particle))
  rw [definition51RestrictConfiguration_image,
    same M.particleSet sigma time]
  change partialTrajectory hd positive Lambda Gamma M.particleSet
    (definition51RestrictConfiguration M.particleSet
      (fun label => initial (sigma label))) time
    ((definition51SubsetLabelRelabelEquiv sigma M.particleSet).symm
    ((definition51SubsetLabelRelabelEquiv sigma M.particleSet)
      (M.lineLabelEquiv (Identity.equivFin.symm particle)))) = _
  rw [Equiv.symm_apply_apply]

/-- Actual Definition 5.3 events, including the Footnote 7 clause, are
covariant on one full-initial conull set before every permutation, layer,
molecule and closed-window width. No event support is assumed. -/
theorem ae_actualMoleculeEvent_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (sigma : Equiv.Perm (Definition46ParticleLabel N)) (ell : ℕ)
        (M : Definition53OneLayerCMolecule N ell) (tau : ℝ≥0),
        actualMoleculeEvent hd positive Lambda Gamma tau
            (definition53RelabelOneLayerCMolecule sigma M) initial ↔
          actualMoleculeEvent hd positive Lambda Gamma tau M
            (fun label => initial (sigma label)) := by
  filter_upwards [ae_moleculePartialTrajectory_relabel hd positive Lambda Gamma]
    with initial same
  intro sigma ell M tau
  unfold actualMoleculeEvent MoleculeEvent
  rw [same sigma ell M]
  constructor
  · rintro ⟨witness⟩
    exact ⟨⟨witness.reduction, witness.particleLines, witness.noUnexpectedPrecollisions⟩⟩
  · rintro ⟨witness⟩
    exact ⟨⟨witness.reduction, witness.particleLines, witness.noUnexpectedPrecollisions⟩⟩

end
end Boltzmann.HardSphere.Section5ActualAE
