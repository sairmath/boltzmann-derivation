module

public import Boltzmann.HardSphere.Section5GeometricProductMajorantIntegral
public import Boltzmann.HardSphere.Section5SourcePieceForestIntegral
public import Boltzmann.HardSphere.Section5FullSourceDeletion

/-!
# The original literal forest and piece-volume geometric majorant

The accepted structural coordinate map identifies the actual product of
piece nonroot volumes and epsilon factors. The literal original forest is
identified with the whole initial-link factor before applying the new
geometric majorant. Whole and piece deletions are constructed from fullness.
No recursive Tonelli interchange or outer class sum is asserted here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5GeometricLiteralForestMajorant
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine Section5SpliceMeasure Section5SpliceWeight
open Section5SourcePieceUnsignedQIntegral Section5SourcePieceForestIntegral
open Section5GeometricOperatorProduct Definition322323GeometricDynamicsIntegral
open Section5GeometricProductMajorantIntegral
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The actual literal L input, original product volumes, all epsilon
factors and genuine geometric piece operators are bounded by the SAME
whole geometric absolute-Q integral. All deletion witnesses and coordinate
maps are supplied internally. ONE root conull set precedes every original
forest, density and boundary choice; infinity is retained. -/
theorem geometricSourcePiece_literalForest_positive_majorant
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let structural := Section15StructuralSequence.ofRegular sequence
    let source := equation588CandidateMoleculeData sequence
    let deleted := section5FullSourcePieceDeletion structural full
    let globalDeleted := section5FullSourceWholeDeletion structural full
    ∃ coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        NonrootLine (sequence.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d source,
      (∀ z piece (line : NonrootLine (sequence.pieces piece).1.data.layers),
        ∃ target : NonrootLine source.layers,
          target.1 = equation588PieceLineToCandidateRaw sequence piece line.1 ∧
          coordinates z target = z piece line) ∧
      MeasurePreserving coordinates ∧
      associatedIntegralEpsilonFactor d source epsilon =
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon) ∧
      ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
        ∀ (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
          (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
          (fA : ApproximateOneParticleDensity d)
          (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link →
            InitialLinkBoundaryConvention),
        let input := sourcePieceLiteralForestBirthInput structural forest realizes labels tau epsilon fA boundary
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) *
          (∫⁻ z, ENNReal.ofReal
            (operatorProduct structural deleted labels pieceLabels hd positive tau input
              (assembleMoleculeConfiguration labels (root, coordinates z)))) ≤
          geometricUnsignedIntegral globalDeleted labels (by exact Nat.le_refl 1) hd positive tau fA
            (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) root := by
  let structural := Section15StructuralSequence.ofRegular sequence
  let source := equation588CandidateMoleculeData sequence
  let deleted := section5FullSourcePieceDeletion structural full
  let globalDeleted := section5FullSourceWholeDeletion structural full
  obtain ⟨coordinates, owners, preserving, factor, _shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear structural d epsilon positive
  refine ⟨coordinates, owners, preserving, factor, ?_⟩
  filter_upwards [ae_root_geometricBirthProduct_lintegral_le_absoluteQ sequence full globalDeleted
    deleted labels pieceLabels hd positive tau] with root bound
  intro forest realizes fA boundary
  let globalBoundary := fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)
  have inputs : sourcePieceLiteralForestBirthInput structural forest realizes labels tau epsilon fA boundary =
      sourcePieceUnsignedBirthInput structural labels tau epsilon fA globalBoundary := by
    funext z
    dsimp only [sourcePieceLiteralForestBirthInput, sourcePieceUnsignedBirthInput]
    congr 1
    exact (structuralSplice_initialLinkFactor_eq_literalForestProduct structural forest realizes
      (pieceLabels (equation588FirstPositiveLayer ell)) labels boundary epsilon z).symm
  have result := bound fA globalBoundary
  rw [← inputs] at result
  have prefactor :
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) := by
    rw [factor, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)]
    rfl
  let integrand : MoleculeNonrootConfiguration d source → ℝ≥0∞ := fun nonroot => ENNReal.ofReal
    (operatorProduct structural deleted labels pieceLabels hd positive tau
      (sourcePieceLiteralForestBirthInput structural forest realizes labels tau epsilon fA boundary)
      (assembleMoleculeConfiguration labels (root, nonroot)))
  have integralEq := preserving.lintegral_comp_emb coordinates.measurableEmbedding integrand
  have productEq := (congrArg (fun value => value * (∫⁻ z, integrand (coordinates z))) prefactor).trans
    (congrArg (fun value => ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) * value) integralEq)
  exact productEq.le.trans result

end
end Boltzmann.HardSphere.Section5GeometricLiteralForestMajorant
