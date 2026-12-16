module

public import Boltzmann.HardSphere.Section5ActualSourcePieceSupport
public import Boltzmann.Molecule.Definition317GeometricGateNormalForm

/-!
# Geometric gate normal forms at the true original piece boundaries

Original physical collision-word transport and the complete original
particle inclusion pull ordinary local conull statements back to ONE
original-initial conull set before all whole reductions and all pieces.
The actual boundary is read directly from the given whole history. No
identity with an ordered geometric stage or selected piece support is
assumed. The C-reader uses the same genuine AllO deletion and labels.

The gate normal form retains its original initial-past residual. Its
contactwise implication remains a separate proof obligation; this module
supplies the legitimate boundary use of the already proved local theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ActualBoundaryGeometry
open Classical Boltzmann.Molecule MeasureTheory
open Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- On one original-initial conull set, every actual whole reduction has
all prescribed local conull properties at its TRUE original piece starts.
The full original particle carriers and arbitrary named charts remain. -/
theorem ae_actualReduction_sourcePiece_boundary_properties
    (sequence : Section15StructuralSequence parameters ell H)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (properties : ∀ piece, Configuration d (sequence.pieces piece).1.data.incidence.lineCount → Prop)
    (almost : ∀ piece, ∀ᵐ phases ∂volume, properties piece phases) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (_whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → ∀ piece : PositiveCumulantLayerIndex ell.1,
          properties piece (fun particle => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) := by
  have each (piece : PositiveCumulantLayerIndex ell.1) :
      ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
        ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
          (_whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
          gamma 0 = initial → properties piece
            (fun particle => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) := by
    let source := equation588CandidateMoleculeData sequence
    let embedding : Fin (sequence.pieces piece).1.data.incidence.lineCount ↪
        Fin source.incidence.lineCount :=
      ⟨fun particle => labels (equation588PieceLineToCandidateRaw sequence piece
        ((pieceLabels piece).symm particle)), by
        intro first second equal
        exact (pieceLabels piece).symm.injective
          (equation588PieceLineToCandidateRaw_injective sequence piece (labels.injective equal))⟩
    let start : ℝ≥0 := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
    have bounded : start ≤ associatedTransportTime source tau.1 := by
      have indexBound : piece.1 - 1 ≤ ell.1 :=
        (Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2
      change _ ≤ ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1
      rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast indexBound) zero_le
    exact ae_actualReduction_physicalQuery_restrict source hd positive tau.1 start bounded
      embedding (properties piece) (almost piece)
  filter_upwards [ae_all_iff.mpr each] with initial good
  intro gamma whole initialized piece
  exact good piece gamma whole initialized

/-- The SAME physical boundary also supplies every ordinary conull
property on the original deleted C-reader coordinates. Its chart is only
the existing physical particle renaming, with no time or velocity shear. -/
theorem ae_actualReduction_sourcePiece_deleted_boundary_properties
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (properties : ∀ piece, Configuration d (deleted piece).target.incidence.lineCount → Prop)
    (almost : ∀ piece, ∀ᵐ phases ∂volume, properties piece phases) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (_whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → ∀ piece : PositiveCumulantLayerIndex ell.1,
          properties piece ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d
            (fun particle => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))) := by
  apply ae_actualReduction_sourcePiece_boundary_properties sequence labels pieceLabels hd positive tau
    (fun piece phases => properties piece
      ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d phases))
  intro piece
  have preserving : MeasurePreserving
      ((deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d) volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin (deleted piece).target.incidence.lineCount => PhasePoint d)
      (finCongr (deleted piece).deletion.lineCount_eq)
  exact preserving.quasiMeasurePreserving.ae (almost piece)

/-- At every TRUE original piece boundary, the actual C-reader has the
literal geometric gate normal form for all admissible closed histories,
queries and pairs, on ONE whole-initial conull set. The initial-past
residual is retained exactly, without a supplied boundary-genericity fact. -/
theorem ae_actualReduction_sourcePiece_geometric_gate_normalForm
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (_whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → ∀ piece : PositiveCumulantLayerIndex ell.1,
          let targetLabels := (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)
          let boundary := (deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d
            (fun particle => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
              (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
          ∀ (localGamma : RawTrajectory d (deleted piece).target.incidence.lineCount)
            (actual : AssociatedTopologicalReduction (deleted piece).target epsilon localGamma tau.1),
            localGamma 0 = boundary → actual.lineParticleEquiv = targetLabels →
            AdmissibleTrajectory epsilon localGamma →
            ∀ query : ℝ≥0, query ≤ associatedTransportTime (deleted piece).target tau.1 →
              ∀ (history : AdmissibleHistory d (deleted piece).target.incidence.lineCount epsilon query),
                history.1 = restrictTrajectory localGamma query →
                ∀ pair : DistinctParticlePair (deleted piece).target.incidence.lineCount,
                  definition317GeometricGoverning tau.1 targetLabels query history pair = true ↔
                    MoleculePrescribedGate (deleted piece).target targetLabels (actual.completedBefore query) pair ∨
                      InitialPastResidual targetLabels actual query pair := by
  exact ae_actualReduction_sourcePiece_deleted_boundary_properties sequence deleted labels pieceLabels
    hd positive tau _ (fun piece => ae_actualReduction_geometric_gate_iff
      (deleted piece).wellFormed (deleted piece).isCMolecule
      ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)) hd positive tau)

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ActualBoundaryGeometry
