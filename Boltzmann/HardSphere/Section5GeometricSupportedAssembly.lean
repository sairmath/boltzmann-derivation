module

public import Boltzmann.HardSphere.Section5GeometricSupportHistory
public import Boltzmann.HardSphere.Section5GeometricSupportAssembly

/-!
# Whole physical histories assembled from actual geometric piece supports

The original piece supports construct an actual original whole reduction,
its initial state and labels, its complete piecewise physical history, and
the endpoint of the literal T1/geometric-pieces/T2 composition. The result
retains every original piece particle and both layer endpoints. It makes
no claim that the assembled history obeys the whole geometric governing
law or belongs to the whole selected geometric support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportedAssembly
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSourceNullImages
open Section5GeometricSupportAssembly Section5GeometricSupportHistory
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every actual original geometric piece support supplies a whole physical
reduction whose closed piece histories and final endpoint agree exactly
with the literal geometric stages and composition. The whole reduction is
constructed here, not assumed. Whole SELECTED geometric support remains
a separate assertion requiring the genuine whole governing law. -/
theorem ae_geometricPieceSupport_original_history
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        (fun particle => stage sequence deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) ∈
            geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
          composition sequence deleted labels pieceLabels hd positive tau initial =
            gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) ∧
          ∀ piece (query : ℝ≥0), query ≤ tau.1 →
            ∀ line : (sequence.pieces piece).1.data.incidence.Line,
              geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
                (fun particle => stage sequence deleted labels pieceLabels hd positive tau
                  (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
                  (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
                query ((pieceLabels piece) line) =
                  gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
                    (labels (equation588PieceLineToCandidateRaw sequence piece line)) := by
  filter_upwards [ae_geometricStages_originalReduction sequence deleted labels pieceLabels hd positive tau,
    ae_actualSupports_original_history sequence deleted labels pieceLabels hd positive tau,
    ae_actualSupports_original_endpoint sequence deleted labels pieceLabels hd positive tau]
    with initial assemble history endpoint
  intro supported
  choose reductions named using supported
  obtain ⟨gamma, actual, initialized, actualNamed, _clocks⟩ := assemble reductions named
  exact ⟨gamma, actual, initialized, actualNamed,
    endpoint gamma actual initialized actualNamed reductions named,
    history gamma actual initialized actualNamed reductions named⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportedAssembly
