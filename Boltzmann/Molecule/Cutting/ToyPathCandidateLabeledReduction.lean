module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateTrajectoryCarrier
public import Boltzmann.Molecule.LabeledAssociatedTopologicalReduction
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Original normalized labels of the actual candidate reduction

The native reduction's proved original segment-owner identity cancels the
existing inverse particle-coordinate map. The result is the original
canonical normalized line chart, without a cardinality correspondence or a
new label-match hypothesis. The final certificate concerns this actual
pulled-back trajectory; it makes no prescribed-flow or nonzero-integral claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- The native reduction's actual segment-owner identity becomes precisely
the original canonical normalized line labeling after the existing physical
particle pullback. No separately assumed label-match conclusion is used. -/
theorem candidateAssociatedReductionOnLineCount_matchesLabels
    {d : ℕ} {gamma : RawTrajectory d ((2 * m + 2) + 2)}
    {epsilon : ℝ} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction (M).data epsilon gamma tau)
    (howner : ∀ (segment : (M).data.incidence.MaximalOvSegment)
      (edge : (M).data.incidence.Edge), edge ∈ segment.val →
      (reduction.segmentPieceEquiv segment).val.particle =
        candidateLineEquivParticle parameters hL m hcap₁ hcap₂
          ((M).data.incidence.lineOfEdge edge)) :
    AssociatedTopologicalReduction.MatchesNormalizedLineLabels
      (MoleculeDataIso.canonicalNormalizedLineLabeling (M).data)
      (candidateAssociatedReductionOnLineCount parameters hL m hcap₁ hcap₂ reduction) := by
  intro edge
  let segment := (M).data.incidence.maximalOvSegmentOf edge
  rw [(candidateAssociatedReductionOnLineCount_preserves
    parameters hL m hcap₁ hcap₂ reduction).2.2 segment]
  rw [howner segment edge ((M).data.incidence.mem_maximalOvSegmentOf edge)]
  change Identity.equivFin
    ((candidateLineEquivParticle parameters hL m hcap₁ hcap₂).symm
      (candidateLineEquivParticle parameters hL m hcap₁ hcap₂
        ((M).data.incidence.lineOfEdge edge))) =
      Identity.equivFin ((M).data.incidence.lineOfEdge edge)
  rw [Equiv.symm_apply_apply]

/-- The supplied actual native reduction and its original segment-owner
identity give the original labeled associated-reduction certificate on the
original line-count trajectory and canonical original line chart. This
asserts no identification with a separately chosen prescribed flow. -/
theorem candidate_reducesByLabeledAssociatedTopologicalReductionCertificate
    {d : ℕ} {gamma : RawTrajectory d ((2 * m + 2) + 2)} {epsilon : ℝ}
    (tau : PositiveLayerWidth)
    (reduction : AssociatedTopologicalReduction (M).data epsilon gamma tau.1)
    (howner : ∀ (segment : (M).data.incidence.MaximalOvSegment)
      (edge : (M).data.incidence.Edge), edge ∈ segment.val →
      (reduction.segmentPieceEquiv segment).val.particle =
        candidateLineEquivParticle parameters hL m hcap₁ hcap₂
          ((M).data.incidence.lineOfEdge edge)) :
    reducesByLabeledAssociatedTopologicalReductionCertificate d (M).data epsilon tau
      (MoleculeDataIso.canonicalNormalizedLineLabeling (M).data)
      (candidateTrajectoryOnLineCount parameters hL m hcap₁ hcap₂ gamma) :=
  ⟨⟨candidateAssociatedReductionOnLineCount parameters hL m hcap₁ hcap₂ reduction,
    candidateAssociatedReductionOnLineCount_matchesLabels
      parameters hL m hcap₁ hcap₂ reduction howner⟩⟩

end
end Boltzmann.Molecule.ToyPathSequence
