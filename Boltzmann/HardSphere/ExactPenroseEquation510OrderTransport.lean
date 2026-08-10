import Boltzmann.HardSphere.ExactPenroseEquation510PermutedCoherence
import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# Transport of the whole-molecule trajectory along a relabeling

The certified overlap-order event of the permuted coherence boundary
reads the whole-molecule partial trajectory through the ambient
realization.  This module proves the composite conjugacy: under relabel
covariance, the source molecule's trajectory at the pulled-back
configuration is conjugate to the target molecule's trajectory at the
ambient configuration, under the canonical line-index conjugation of the
relabeling.  Both label-side inputs — that the induced ambient
permutation carries the source particle set onto the target particle set
and intertwines the line labels — are theorems of the induced
permutation, so the conjugacy needs no docking data.

Everything here is proved from relabel covariance alone; no boundary is
consumed.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Under relabel covariance, the partial trajectory of a subset at the
pulled-back configuration agrees with the partial trajectory of the
image subset at the ambient configuration, read at any label carried by
the permutation. -/
theorem definition51PartialTrajectory_relabel_subset
    {family : Definition51PartialDynamicsRealization d N epsilon rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance family)
    (sigma : Equiv.Perm (Definition46ParticleLabel N))
    (lambda P : Definition51ParticleSubset N)
    (hP : lambda.image sigma = P)
    (z0 : Definition51FullConfiguration d N) (t : ℝ≥0)
    (sourceLabel : Definition51SubsetLabel lambda)
    (targetLabel : Definition51SubsetLabel P)
    (hvalue : targetLabel.1 = sigma sourceLabel.1) :
    definition51PartialTrajectory family lambda
        (definition51RestrictConfiguration lambda
          (fun label => z0 (sigma label))) t sourceLabel =
      definition51PartialTrajectory family P
        (definition51RestrictConfiguration P z0) t targetLabel := by
  subst hP
  have hlabel : targetLabel =
      definition51SubsetLabelRelabelEquiv sigma lambda sourceLabel :=
    Subtype.ext hvalue
  rw [hlabel, definition51RestrictConfiguration_image sigma lambda z0,
    hcovariant sigma lambda
      (definition51RestrictConfiguration lambda
        (fun label => z0 (sigma label))) t]
  show definition51PartialTrajectory family lambda
      (definition51RestrictConfiguration lambda
        (fun label => z0 (sigma label))) t sourceLabel =
    definition51PartialTrajectory family lambda
      (definition51RestrictConfiguration lambda
        (fun label => z0 (sigma label))) t
      ((definition51SubsetLabelRelabelEquiv sigma lambda).symm
        ((definition51SubsetLabelRelabelEquiv sigma lambda)
          sourceLabel))
  rw [Equiv.symm_apply_apply]

/-- The whole-molecule trajectory read at one line index is the selected
partial trajectory of the ambient particle set at the corresponding
subset label. -/
theorem definition57ExactMoleculePartialTrajectory_eq_partialTrajectory
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) (t : ℝ≥0)
    (index : Fin M.molecule.data.incidence.lineCount) :
    definition57ExactMoleculePartialTrajectory truncated M ambient z0 t
        index =
      definition51PartialTrajectory truncated.partialDynamics
        ambient.particleSet
        (definition51RestrictConfiguration ambient.particleSet z0) t
        (ambient.lineLabelEquiv (Identity.equivFin.symm index)) :=
  rfl

/-- Under relabel covariance, the source molecule's trajectory at the
pulled-back configuration is conjugate to the target molecule's
trajectory under the canonical line-index conjugation: both label-side
inputs are theorems of the induced ambient permutation. -/
theorem definition57ExactMoleculePartialTrajectory_relabelConjugate
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    (hcovariant : Definition51PartialDynamicsRelabelCovariance
      truncated.partialDynamics)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (sourceAmbient : Definition57ExactAmbientRealization N source)
    (targetAmbient : Definition57ExactAmbientRealization N target)
    (z0 : Definition51FullConfiguration d N) :
    TrajectoryConjugate
      (definition57ExactMoleculePartialTrajectory truncated source
        sourceAmbient
        (fun label => z0
          (definition57ExactEquation510InducedAmbientPermutation
            relabeling sourceAmbient targetAmbient label)))
      (definition57ExactMoleculePartialTrajectory truncated target
        targetAmbient z0)
      relabeling.dataIso.incidenceIso.lineIndexEquiv := by
  intro t index
  have hindex : Identity.equivFin.symm
      (relabeling.dataIso.incidenceIso.lineIndexEquiv index) =
      relabeling.dataIso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index) := by
    show Identity.equivFin.symm (Identity.equivFin
      (relabeling.dataIso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index))) = _
    rw [Equiv.symm_apply_apply]
  rw [definition57ExactMoleculePartialTrajectory_eq_partialTrajectory,
    definition57ExactMoleculePartialTrajectory_eq_partialTrajectory,
    hindex]
  exact definition51PartialTrajectory_relabel_subset hcovariant
    (definition57ExactEquation510InducedAmbientPermutation relabeling
      sourceAmbient targetAmbient)
    sourceAmbient.particleSet targetAmbient.particleSet
    (definition57ExactEquation510InducedAmbientPermutation_image_particleSet
      relabeling sourceAmbient targetAmbient)
    z0 t
    (sourceAmbient.lineLabelEquiv (Identity.equivFin.symm index))
    (targetAmbient.lineLabelEquiv
      (relabeling.dataIso.incidenceIso.lineEquiv
        (Identity.equivFin.symm index)))
    (definition57ExactEquation510InducedAmbientPermutation_lineLabel
      relabeling sourceAmbient targetAmbient
      (Identity.equivFin.symm index)).symm

end

end Boltzmann.HardSphere
