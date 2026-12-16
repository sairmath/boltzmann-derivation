module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateTrajectoryCarrier
public import Boltzmann.Molecule.Cutting.ToyTrajectoryReaders

/-!
# Identical original readers on the exact original particle carrier

The existing identity-molecule transport reindexes physical particles through
actual line labels. The original global time carriers and the actual phase at
every such time are unchanged. Uniqueness of the affine reader therefore
preserves each original edge phase, while the existing event-time identity
preserves each atom time. This is equality of the actual readers, with no
cardinality correspondence or new choice of phase data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Pulling the physical trajectory back to the original line-count carrier
preserves the complete original edge-phase and atom-time reader pointwise. -/
theorem candidateAssociatedReductionOnLineCount_reader
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    {d : ℕ} {gamma : RawTrajectory d ((2 * m + 2) + 2)}
    {epsilon : ℝ} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction
      (candidate parameters hL m hcap₁ hcap₂).data epsilon gamma tau) :
    let transported := candidateAssociatedReductionOnLineCount
      parameters hL m hcap₁ hcap₂ reduction
    (transported.toyEdgePhase, transported.toyAtomTime) =
      (reduction.toyEdgePhase, reduction.toyAtomTime) := by
  let transported := candidateAssociatedReductionOnLineCount
    parameters hL m hcap₁ hcap₂ reduction
  let e := candidateParticleEquiv parameters hL m hcap₁ hcap₂
  obtain ⟨htime, hpieces, hparticles⟩ :=
    candidateAssociatedReductionOnLineCount_preserves parameters hL m hcap₁ hcap₂ reduction
  apply Prod.ext
  · funext edge
    let segment := (candidate parameters hL m hcap₁ hcap₂).data.incidence.maximalOvSegmentOf edge
    let oldPiece := (reduction.segmentPieceEquiv segment).val
    let newPiece := (transported.segmentPieceEquiv segment).val
    change newPiece.toyVirtualPhase = oldPiece.toyVirtualPhase
    have htimes : newPiece.times = oldPiece.times := hpieces segment
    have hparticle : newPiece.particle = e.symm oldPiece.particle := hparticles segment
    apply newPiece.toyVirtualPhase_unique oldPiece.toyVirtualPhase
    · intro time hmem
      have oldLaw := oldPiece.toyVirtualPhase_spec.1 (htimes ▸ hmem)
      change Boltzmann.position (gamma time (e newPiece.particle)) = _
      rw [hparticle, Equiv.apply_symm_apply]
      exact oldLaw
    · intro time hmem
      have oldLaw := oldPiece.toyVirtualPhase_spec.2 (htimes ▸ hmem)
      change Boltzmann.velocity (gamma time (e newPiece.particle)) = _
      rw [hparticle, Equiv.apply_symm_apply]
      exact oldLaw
  · funext atom
    exact congrArg (fun time : ℝ≥0 => (time : ℝ)) (htime atom)

end
end Boltzmann.Molecule.ToyPathSequence
