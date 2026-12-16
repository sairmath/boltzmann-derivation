module

public import Boltzmann.HardSphere.Section5OriginalUnsignedIntegralNaturality
public import Boltzmann.HardSphere.Section5Equation588LiteralInitialForestIndex
public import Boltzmann.HardSphere.Section5SourcePieceForestIntegral

/-!
# Actual unsigned representative weight on the original literal-forest domain

The domain is the existing independent LiteralInitialForestIndex and its
true CoherentIso on pieces and interfaces. The induced candidate map fixes
the terminal H root labels. Actual unsigned integral naturality therefore
holds on the SAME external H configuration, with the initial boundary
transported through the genuine FIRST-PIECE link equivalence. This is an
AE representative result; no pointwise quotient equality, inherited-label
kernel, extra Full hypothesis or signed-Penrose replacement is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588
open Classical Boltzmann.Molecule MeasureTheory
open Section5OriginalUnsignedIntegralNaturality
open Section15StructuralEngine.Section5SourcePieceForestIntegral
open Section15StructuralEngine.Section5SourcePieceOperatorComposition
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The actual unsigned absolute-Q weight of an original literal-forest
representative, in its SAME terminal H coordinates and canonical internal
chart. The original first-piece boundary is read through the actual
candidate-to-first-piece link equivalence. -/
def literalInitialForestUnsignedWeight
    (input : LiteralInitialForestIndex parameters ell H)
    (deleted : AllODeletedCMolecule (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : (input.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention)
    (root : LabelConfiguration d H) : ℝ≥0∞ :=
  originalUnsignedIntegral deleted
    (MoleculeDataIso.canonicalNormalizedLineLabeling
      (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    (by exact Nat.le_refl 1) hd positive tau fA
    (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink input.toEquation587ExactRegularRepresentativeSequence link))
    (rootConfigurationFromLabels (candidate input.toEquation587ExactRegularRepresentativeSequence)
      (candidate_rootLabelSet input.toEquation587ExactRegularRepresentativeSequence) root)

/-- The actual coherent candidate root map reads back the SAME terminal
H-labeled configuration, pointwise. Only the existing terminal root-label
clause of the true piece/interface isomorphism is used. -/
theorem coherentRootConfigurationFromLabels_map
    (source target : LiteralInitialForestIndex parameters ell H)
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence target.toEquation587ExactRegularRepresentativeSequence)
    {d : ℕ} (root : LabelConfiguration d H) :
    iso.candidateIso.dataIso.rootConfigurationMeasurableEquiv d
        (rootConfigurationFromLabels (candidate target.toEquation587ExactRegularRepresentativeSequence)
          (candidate_rootLabelSet target.toEquation587ExactRegularRepresentativeSequence) root) =
      rootConfigurationFromLabels (candidate source.toEquation587ExactRegularRepresentativeSequence)
        (candidate_rootLabelSet source.toEquation587ExactRegularRepresentativeSequence) root := by
  funext line
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  apply congrArg root
  apply Subtype.ext
  exact iso.candidateIso.rootLabel_map line.1 line.2

private theorem rootConfigurationFromLabels_preserving
    (input : LiteralInitialForestIndex parameters ell H) (d : ℕ) :
    MeasurePreserving (rootConfigurationFromLabels (d := d)
      (candidate input.toEquation587ExactRegularRepresentativeSequence)
      (candidate_rootLabelSet input.toEquation587ExactRegularRepresentativeSequence)) volume volume := by
  let molecule := candidate input.toEquation587ExactRegularRepresentativeSequence
  let names : RootLine molecule.data.layers ≃ {label : ℕ // label ∈ H} :=
    (LineLabeling.rootLineEquivRootLabelSet molecule).trans
      (Equiv.subtypeEquivRight (fun label => by
        change label ∈ (candidate input.toEquation587ExactRegularRepresentativeSequence).labels.rootLabelSet _ ↔ label ∈ H
        rw [candidate_rootLabelSet]))
  let chart := MeasurableEquiv.piCongrLeft (fun _ : RootLine molecule.data.layers => PhasePoint d) names.symm
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : RootLine molecule.data.layers => PhasePoint d) names.symm
  have functionEq : rootConfigurationFromLabels (d := d) molecule
      (candidate_rootLabelSet input.toEquation587ExactRegularRepresentativeSequence) = chart := by
    funext root line
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : RootLine molecule.data.layers => PhasePoint d) names.symm root (names line)
    rw [Equiv.symm_apply_apply] at read
    exact read.symm
  rw [functionEq]
  exact preserving

private theorem coherent_initialBoundary_pullback
    (source target : LiteralInitialForestIndex parameters ell H)
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence target.toEquation587ExactRegularRepresentativeSequence)
    (boundary : (source.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention) :
    (fun link => boundary (equation588CandidateRawLinkEquivFirstPieceLink source.toEquation587ExactRegularRepresentativeSequence
      (iso.candidateIso.dataIso.incidenceIso.linkEquiv.symm link))) =
    (fun link => boundary ((iso.pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv.symm
      (equation588CandidateRawLinkEquivFirstPieceLink target.toEquation587ExactRegularRepresentativeSequence link))) := by
  funext link
  apply congrArg boundary
  apply (iso.pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv.injective
  rw [Equiv.apply_symm_apply]
  have forward := equation588CandidateRawLinkEquivOfPieceIso_firstPieceLink
    source.toEquation587ExactRegularRepresentativeSequence target.toEquation587ExactRegularRepresentativeSequence iso.pieceIso
    (iso.candidateIso.dataIso.incidenceIso.linkEquiv.symm link)
  change equation588CandidateRawLinkEquivFirstPieceLink target.toEquation587ExactRegularRepresentativeSequence
      (iso.candidateIso.dataIso.incidenceIso.linkEquiv (iso.candidateIso.dataIso.incidenceIso.linkEquiv.symm link)) = _ at forward
  rw [Equiv.apply_symm_apply] at forward
  exact forward.symm

/-- Actual unsigned representative naturality on the original literal-L
domain and true CoherentIso, in ONE common terminal H coordinate system.
The target first-piece boundary is the SAME source boundary through the
actual inverse first-piece link map. Both actual AllO choices are arbitrary.
ONE H-root conull set precedes ALL fA and boundary choices, and nonnegative
weights may be infinite. This supplies representative AE equality for the
coherent class consumer without asserting stronger pointwise descent. -/
theorem ae_literalInitialForestUnsignedWeight_coherent
    (source target : LiteralInitialForestIndex parameters ell H)
    (iso : CoherentIso source.toEquation587ExactRegularRepresentativeSequence target.toEquation587ExactRegularRepresentativeSequence)
    (first : AllODeletedCMolecule (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence))
    (second : AllODeletedCMolecule (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : (source.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention),
        literalInitialForestUnsignedWeight source first hd positive tau fA boundary root =
          literalInitialForestUnsignedWeight target second hd positive tau fA
            (fun link => boundary ((iso.pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.linkEquiv.symm link)) root := by
  have natural := ae_originalUnsignedIntegral_iso iso.candidateIso.dataIso first second
    (MoleculeDataIso.canonicalNormalizedLineLabeling
      (equation588CandidateMoleculeData source.toEquation587ExactRegularRepresentativeSequence))
    (MoleculeDataIso.canonicalNormalizedLineLabeling
      (equation588CandidateMoleculeData target.toEquation587ExactRegularRepresentativeSequence))
    iso.candidateIso.dataIso.normalizedLineLabelingCompatible_canonical (by exact Nat.le_refl 1) hd positive tau
  filter_upwards [(rootConfigurationFromLabels_preserving target d).quasiMeasurePreserving.ae natural] with root good
  intro fA boundary
  have result := good fA (fun link => boundary
    (equation588CandidateRawLinkEquivFirstPieceLink source.toEquation587ExactRegularRepresentativeSequence link))
  rw [coherentRootConfigurationFromLabels_map source target iso root,
    coherent_initialBoundary_pullback source target iso boundary] at result
  exact result

/-- The actual H-coordinate representative weight is exactly the original
literal-L / birth-H0 / ordered-piece-operator product integral already
constructed in (5.87)--(5.88). The actual nonroot coordinate map, its owners,
volume, and original epsilon identity are retained, before all fA/boundary
choices on ONE H-root conull set. Thus representative naturality concerns
this original unsigned weight, not a replacement signed-Penrose weight. -/
theorem literalInitialForestUnsignedWeight_original_pieceIntegral
    (input : LiteralInitialForestIndex parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData input.toEquation587ExactRegularRepresentativeSequence))
    (deleted : ∀ piece, AllODeletedCMolecule (input.pieces piece).1.data)
    (originalLabels : ∀ piece, NormalizedLineLabeling (input.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let sequence : Section15StructuralSequence parameters ell H := input.toEquation587ExactRegularRepresentativeSequence
    let source := Section15StructuralEngine.equation588CandidateMoleculeData sequence
    let labels := MoleculeDataIso.canonicalNormalizedLineLabeling source
    ∃ coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        NonrootLine (input.pieces piece).1.data.layers → PhasePoint d) ≃ᵐ MoleculeNonrootConfiguration d source,
      (∀ z piece (line : NonrootLine (input.pieces piece).1.data.layers),
        ∃ target : NonrootLine source.layers,
          target.1 = Section15StructuralEngine.equation588PieceLineToCandidateRaw sequence piece line.1 ∧
          coordinates z target = z piece line) ∧
      MeasurePreserving coordinates ∧
      associatedIntegralEpsilonFactor d source epsilon =
        (∏ piece : PositiveCumulantLayerIndex ell.1,
          associatedIntegralEpsilonFactor d (input.pieces piece).1.data epsilon) ∧
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        ∀ (fA : ApproximateOneParticleDensity d)
          (boundary : (input.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention),
        literalInitialForestUnsignedWeight input globalDeleted hd positive tau fA boundary root =
          (∏ piece : PositiveCumulantLayerIndex ell.1,
            ENNReal.ofReal (associatedIntegralEpsilonFactor d (input.pieces piece).1.data epsilon)) *
            (∫⁻ z, ENNReal.ofReal
              (equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau
                (sourcePieceLiteralForestBirthInput sequence input.forest input.realizes labels tau epsilon fA boundary)
                (assembleMoleculeConfiguration labels
                  (rootConfigurationFromLabels (candidate input.toEquation587ExactRegularRepresentativeSequence)
                    (candidate_rootLabelSet input.toEquation587ExactRegularRepresentativeSequence) root, coordinates z)))) := by
  let sequence : Section15StructuralSequence parameters ell H := input.toEquation587ExactRegularRepresentativeSequence
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling (Section15StructuralEngine.equation588CandidateMoleculeData sequence)
  obtain ⟨coordinates, owners, preserving, factor, almostAll⟩ := sourcePiece_literalForest_positive_integral sequence
    globalDeleted deleted labels originalLabels hd positive tau
  refine ⟨coordinates, owners, preserving, factor, ?_⟩
  filter_upwards [(rootConfigurationFromLabels_preserving input d).quasiMeasurePreserving.ae almostAll] with root good
  intro fA boundary
  exact (good input.forest input.realizes fA boundary).symm

end
end Boltzmann.HardSphere.Section5Equation588
