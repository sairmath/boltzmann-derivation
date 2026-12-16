module

public import Boltzmann.HardSphere.Section5LiteralForestUnsignedNaturality

/-!
# Naturality of the original literal-forest piece-product integral

This consumer compares the two original ordered piece-product integrals
on the same terminal H configuration. Each side keeps its own original
forest, actual piece deletions, normalized piece charts, product epsilon
factor and complete nonroot product volume. Any genuine volume-preserving
piece-to-native nonroot chart can be used, in particular the literal-owner
charts constructed by the original forest integral theorem. The boundary
is transported only by the actual first-piece link isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5SourcePieceForestIntegral
open Section15StructuralEngine.Section5SourcePieceOperatorComposition
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The original unsigned piece-product integral, with the actual literal
forest L and all original birth/H0 and epsilon factors. Its integration
domain is the full product of the original pieces' nonroot coordinates. -/
def literalInitialForestPieceUnsignedWeight
    (input : LiteralInitialForestIndex parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (input.pieces piece).1.data)
    (originalLabels : ∀ piece, NormalizedLineLabeling (input.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (input.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    (fA : ApproximateOneParticleDensity d)
    (boundary : (input.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d H) : ℝ≥0∞ :=
  let sequence : Section15StructuralSequence parameters ell H := input.toEquation587ExactRegularRepresentativeSequence
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling
    (Section15StructuralEngine.equation588CandidateMoleculeData sequence)
  (∏ piece : PositiveCumulantLayerIndex ell.1,
    ENNReal.ofReal (associatedIntegralEpsilonFactor d (input.pieces piece).1.data epsilon)) *
    (∫⁻ z, ENNReal.ofReal
      (equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau
        (sourcePieceLiteralForestBirthInput sequence input.forest input.realizes labels tau epsilon fA boundary)
        (assembleMoleculeConfiguration labels
          (rootConfigurationFromLabels (candidate input.toEquation587ExactRegularRepresentativeSequence)
            (candidate_rootLabelSet input.toEquation587ExactRegularRepresentativeSequence) root, coordinates z))))

private theorem pieceWeight_eq_of_preserving
    (input : LiteralInitialForestIndex parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (input.pieces piece).1.data)
    (originalLabels : ∀ piece, NormalizedLineLabeling (input.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : (∀ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (input.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    (firstPreserving : MeasurePreserving first) (secondPreserving : MeasurePreserving second)
    (fA : ApproximateOneParticleDensity d)
    (boundary : (input.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d H) :
    literalInitialForestPieceUnsignedWeight input deleted originalLabels hd positive tau first fA boundary root =
      literalInitialForestPieceUnsignedWeight input deleted originalLabels hd positive tau second fA boundary root := by
  let sequence : Section15StructuralSequence parameters ell H := input.toEquation587ExactRegularRepresentativeSequence
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling
    (Section15StructuralEngine.equation588CandidateMoleculeData sequence)
  let integrand := fun nonroot : MoleculeNonrootConfiguration d
      (Section15StructuralEngine.equation588CandidateMoleculeData sequence) => ENNReal.ofReal
    (equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau
      (sourcePieceLiteralForestBirthInput sequence input.forest input.realizes labels tau epsilon fA boundary)
      (assembleMoleculeConfiguration labels
        (rootConfigurationFromLabels (candidate input.toEquation587ExactRegularRepresentativeSequence)
          (candidate_rootLabelSet input.toEquation587ExactRegularRepresentativeSequence) root, nonroot)))
  have equal : (∫⁻ z, integrand (first z)) = ∫⁻ z, integrand (second z) :=
    (firstPreserving.lintegral_comp_emb first.measurableEmbedding integrand).trans
      (secondPreserving.lintegral_comp_emb second.measurableEmbedding integrand).symm
  exact congrArg (fun value =>
    (∏ piece : PositiveCumulantLayerIndex ell.1,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (input.pieces piece).1.data epsilon)) * value) equal

/-- The original piece-product weight reads back the actual whole weight
on ONE H-root conull set before ALL densities and first-piece boundaries.
Only the chosen nonroot chart's true volume preservation is used; actual
literal-owner charts already exist by the forest integral construction. -/
theorem ae_literalInitialForestPieceUnsignedWeight_eq_whole
    (input : LiteralInitialForestIndex parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    (deleted : ∀ piece, AllODeletedCMolecule (input.pieces piece).1.data)
    (originalLabels : ∀ piece, NormalizedLineLabeling (input.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (input.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    (preserving : MeasurePreserving coordinates) :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : (input.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention),
      literalInitialForestPieceUnsignedWeight input deleted originalLabels hd positive tau coordinates fA boundary root =
        literalInitialForestUnsignedWeight input globalDeleted hd positive tau fA boundary root := by
  obtain ⟨native, _owners, nativePreserving, _factor, almostAll⟩ :=
    literalInitialForestUnsignedWeight_original_pieceIntegral input globalDeleted deleted originalLabels hd positive tau
  filter_upwards [almostAll] with root good
  intro fA boundary
  exact (pieceWeight_eq_of_preserving input deleted originalLabels hd positive tau
    coordinates native preserving nativePreserving fA boundary root).trans (good fA boundary).symm

/-- Genuine coherent representative naturality of the ORIGINAL two
piece-product integrals. Each actual piece deletion and original chart
family is arbitrary. The H root is unchanged, the first-piece boundary
uses the actual inverse link map, and ONE root conull set precedes ALL fA
and boundary choices. Infinite nonnegative weights are included. -/
theorem ae_literalInitialForestPieceUnsignedWeight_coherent
    (source target : LiteralInitialForestIndex parameters ell H)
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence target.toEquation587ExactRegularRepresentativeSequence)
    (first : AllODeletedCMolecule (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence))
    (second : AllODeletedCMolecule (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
    (sourceDeleted : ∀ piece, AllODeletedCMolecule (source.pieces piece).1.data)
    (targetDeleted : ∀ piece, AllODeletedCMolecule (target.pieces piece).1.data)
    (sourceLabels : ∀ piece, NormalizedLineLabeling (source.pieces piece).1.data.incidence)
    (targetLabels : ∀ piece, NormalizedLineLabeling (target.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (sourceCoordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (source.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence))
    (targetCoordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
      NonrootLine (target.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ
        MoleculeNonrootConfiguration d (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
    (sourcePreserving : MeasurePreserving sourceCoordinates)
    (targetPreserving : MeasurePreserving targetCoordinates) :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : (source.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention),
      literalInitialForestPieceUnsignedWeight source sourceDeleted sourceLabels hd positive tau sourceCoordinates fA boundary root =
        literalInitialForestPieceUnsignedWeight target targetDeleted targetLabels hd positive tau targetCoordinates fA
          (fun link => boundary ((iso.pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv.symm link)) root := by
  filter_upwards [ae_literalInitialForestPieceUnsignedWeight_eq_whole source first sourceDeleted sourceLabels
      hd positive tau sourceCoordinates sourcePreserving,
    ae_literalInitialForestPieceUnsignedWeight_eq_whole target second targetDeleted targetLabels
      hd positive tau targetCoordinates targetPreserving,
    ae_literalInitialForestUnsignedWeight_coherent source target iso first second hd positive tau]
      with root sourceEq targetEq natural
  intro fA boundary
  exact (sourceEq fA boundary).trans ((natural fA boundary).trans
    (targetEq fA (fun link => boundary
      ((iso.pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv.symm link))).symm)

end
end Boltzmann.HardSphere.Section5Equation588
