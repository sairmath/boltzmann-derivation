module

public import Boltzmann.HardSphere.Section5SourcePiecePositiveIntegral
public import Boltzmann.HardSphere.Section5StructuralSpliceInitialForestWeight

/-!
# Literal original-forest input in the actual positive piece-product integral

The left integrand now contains the actual original forest-edge product,
with its real distances, near/far factors, epsilon and selected boundaries,
as well as all original birth and H0 factors. The actual forest realizes
the first piece; its existing literal link equivalence identifies the input
before applying the proved operator/measure consumer. No outer weighted
class multiplicity or physical recurrence is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceForestIntegral
open Classical Boltzmann.Molecule MeasureTheory
open Boltzmann.HardSphere.Section5Equation588
open Section5SourcePieceOperatorComposition Section5SourcePieceUnsignedQIntegral
open Section5SourcePiecePositiveIntegral Section5SpliceWeight
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The literal original L-edge product and original birth/H0 factors
on the actual full structural configuration, with no supplied weight identity. -/
def sourcePieceLiteralForestBirthInput
    (sequence : Section15StructuralSequence parameters ell H)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention)
    (z : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) : ℝ :=
  let initialLine := ((sequence.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
    (sequence.roots (equation588ZeroRootIndex ell)) (by
      rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
      exact sequence.previousRoot_subset_labelSet _)).symm
  (∏ edge : forest.Edge,
    initialLinkDistanceFactor (boundary (forest.linkEquivOfRealizes
      (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes edge)) d epsilon
      (literalInitialForestDistance (fun vertex => z (labels
        (equation588FirstPieceLineToCandidateRaw sequence
          (forest.vertexEmbeddingOfRealizes (sequence.pieces (equation588FirstPositiveLayer ell)).1 realizes
            (equation588Piece_singleLayerAt sequence (equation588FirstPositiveLayer ell)).1 vertex).1))) edge.1)) *
    ((∏ piece : PositiveCumulantLayerIndex ell.1,
      ∏ line : {line : (sequence.pieces piece).1.data.incidence.Line //
        (sequence.pieces piece).1.labels line ∉ sequence.roots (equation587PreviousRootIndex piece)},
        |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
          (z (labels (equation588PieceLineToCandidateRaw sequence piece line.1)))|) *
    ∏ initial : {label : ℕ // label ∈ sequence.roots (equation588ZeroRootIndex ell)},
      |fA 0 (z (labels (equation588PieceLineToCandidateRaw sequence (equation588FirstPositiveLayer ell)
        (initialLine initial).1)))|)

private theorem literalInput_eq
    (sequence : Section15StructuralSequence parameters ell H)
    (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
    (realizes : forest.Realizes (sequence.pieces (equation588FirstPositiveLayer ell)).1)
    (firstLabels : NormalizedLineLabeling (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention) :
    sourcePieceLiteralForestBirthInput sequence forest realizes labels tau epsilon fA boundary =
      sourcePieceUnsignedBirthInput sequence labels tau epsilon fA
        (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)) := by
  funext z
  dsimp only [sourcePieceLiteralForestBirthInput, sourcePieceUnsignedBirthInput]
  congr 1
  exact (structuralSplice_initialLinkFactor_eq_literalForestProduct sequence forest realizes
    firstLabels labels boundary epsilon z).symm

/-- Original forest L, birth factors, ordered unsigned piece operators,
piece nonroot product volumes and all epsilon weights combine into the
whole original absolute-Q integral. The coordinate witnesses retain their
literal native line owners. ONE conull root set works before ALL original
forests realizing the first piece, densities and boundary choices; infinite
positive integrals are included. This is the per-sequence consumer for
(5.87)--(5.88), including structural exceptional terminals. -/
theorem sourcePiece_literalForest_positive_integral
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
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
          (boundary : (sequence.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention),
        let input := sourcePieceLiteralForestBirthInput sequence forest realizes labels tau epsilon fA boundary
        let absoluteQ := absoluteAssociatedInputQ (data := source) (by exact Nat.le_refl 1) labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary (equation588CandidateMoleculeData_wellFormed sequence)
            labels epsilon (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link)))
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          ENNReal.ofReal (associatedIntegralEpsilonFactor d (sequence.pieces piece).1.data epsilon)) *
          (∫⁻ z, ENNReal.ofReal
            (equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau input
              (assembleMoleculeConfiguration labels (root, coordinates z)))) =
          ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
            (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
              (equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau absoluteQ
                (assembleMoleculeConfiguration labels (root, nonroot)))) := by
  obtain ⟨coordinates, owners, preserving, factor, almostAll⟩ := sourcePiece_original_positive_integral
    sequence globalDeleted deleted labels originalLabels hd positive tau
  refine ⟨coordinates, owners, preserving, factor, ?_⟩
  filter_upwards [almostAll] with root good
  intro forest realizes fA boundary
  have result := good fA (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink sequence link))
  rw [← literalInput_eq sequence forest realizes (originalLabels (equation588FirstPositiveLayer ell)) labels tau epsilon fA boundary] at result
  exact result

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceForestIntegral
