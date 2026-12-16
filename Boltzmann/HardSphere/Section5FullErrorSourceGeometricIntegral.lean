module

public import Boltzmann.HardSphere.Section5FullErrorSourceGeometricProduct
public import Boltzmann.HardSphere.Section5FullSourceGeometricHistoryIntegral

/-!
# The original exceptional PAPER history and the same whole geometric Q

The terminal nonroots and the original regular-prefix history are read from
the existing structural piece coordinates. The prefix chart and its volume
law are reused verbatim. All geometric comparisons precede the positive
integral, which may be infinite.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceGeometricIntegral

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section5FullSourcePaperHistory Section5FullSourcePaperHistoryGeometricReadback
open Section5FullSourceGeometricHistoryIntegral Section5FullErrorSourceJointGeometric
open Section5FullErrorSourceGeometricProduct Section15StructuralEngine
open Section5GeometricCSourceWeight Section5ExceptionalTerminalPositiveIntegral
open Section5GeometricOperatorProduct Section5SourcePieceForestIntegral
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (previous : Finset ℕ)
  (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private def previousLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr
    ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private abbrev prior := sequence (ell := previousLayer two) (normalizedSections parameters) choice
private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule
private abbrev S := fullErrorSourceSequence two retained previous included choice
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData (S two retained previous included choice)

include retained included in
private theorem previous_positive : ∀ label ∈ previous, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((terminal retained).labels.mem_labelSet label).mp (included member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds retained line)).1

private def originalPiece : Option (PositiveCumulantLayerIndex (ell.1 - 1)) → LabeledMolecule
  | none => terminal retained
  | some piece => ((prior two previous choice).pieces piece).1

private def equalIso {first second : LabeledMolecule} (same : first = second) :
    MoleculeDataIso first.data second.data := by
  subst second
  exact MoleculeDataIso.refl first.data

private theorem piece_eq (index : Option (PositiveCumulantLayerIndex (ell.1 - 1))) :
    ((S two retained previous included choice).pieces
      (fullErrorSourcePieceIndexEquiv (ell := ell) index)).1 =
      originalPiece two retained previous choice index := by
  cases index with
  | none => exact fullErrorSourceTerminalPiece two retained previous included choice
  | some piece => exact fullErrorSourceLowerPiece two retained previous included choice piece

private def pieceIso (index : Option (PositiveCumulantLayerIndex (ell.1 - 1))) :=
  equalIso (piece_eq two retained previous included choice index).symm

variable (full : ∀ piece, ((prior two previous choice).pieces piece).1.data.IsFull)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (ell := previousLayer two) (normalizedSections parameters) choice).Edge →
    InitialLinkBoundaryConvention)

private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History := historyCarrier
  (paperHistoryKernel (ell := previousLayer two) choice full
    (previous_positive retained previous included) hd positive tau fA boundary (ell.1 - 1) le_rfl)
private abbrev PieceNonroot (piece : PositiveCumulantLayerIndex ell.1) :=
  MoleculeNonrootConfiguration d ((S two retained previous included choice).pieces piece).1.data
private abbrev OriginalNonroot (index : Option (PositiveCumulantLayerIndex (ell.1 - 1))) :=
  MoleculeNonrootConfiguration d (originalPiece two retained previous choice index).data

private def enumeratePieces :
    (∀ piece : PositiveCumulantLayerIndex ell.1, PieceNonroot (d := d) two retained previous included choice piece) ≃ᵐ
      (∀ index : Option (PositiveCumulantLayerIndex (ell.1 - 1)),
        PieceNonroot (d := d) two retained previous included choice
          (fullErrorSourcePieceIndexEquiv (ell := ell) index)) :=
  (MeasurableEquiv.piCongrLeft (PieceNonroot (d := d) two retained previous included choice)
    (fullErrorSourcePieceIndexEquiv (ell := ell))).symm

private theorem enumeratePieces_preserving :
    MeasurePreserving (enumeratePieces (d := d) two retained previous included choice) :=
  (volume_measurePreserving_piCongrLeft (PieceNonroot (d := d) two retained previous included choice)
    (fullErrorSourcePieceIndexEquiv (ell := ell))).symm _

private def alignPieces :
    (∀ index : Option (PositiveCumulantLayerIndex (ell.1 - 1)),
        PieceNonroot (d := d) two retained previous included choice
          (fullErrorSourcePieceIndexEquiv (ell := ell) index)) ≃ᵐ
      (∀ index, OriginalNonroot (d := d) two retained previous choice index) :=
  MeasurableEquiv.piCongrRight (fun index =>
    (pieceIso two retained previous included choice index).nonrootConfigurationMeasurableEquiv d)

private theorem alignPieces_preserving :
    MeasurePreserving (alignPieces (d := d) two retained previous included choice) :=
  volume_preserving_pi (fun index =>
    (pieceIso two retained previous included choice index).measurePreserving_nonrootConfigurationMeasurableEquiv d)

private def splitOriginalPieces :
    (∀ index, OriginalNonroot (d := d) two retained previous choice index) ≃ᵐ
      MoleculeNonrootConfiguration d (terminal retained).data ×
        (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
          MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data) :=
  (MeasurableEquiv.piOptionEquivProd (OriginalNonroot (d := d) two retained previous choice)).trans
    MeasurableEquiv.prodComm

private theorem splitOriginalPieces_preserving :
    MeasurePreserving (splitOriginalPieces (d := d) two retained previous choice)
      (volume : Measure (∀ index, OriginalNonroot (d := d) two retained previous choice index))
      ((volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)).prod
        (volume : Measure (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
          MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data))) := by
  let split := MeasurableEquiv.piOptionEquivProd (OriginalNonroot (d := d) two retained previous choice)
  have inverse : MeasurePreserving split.symm
      ((volume : Measure (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
          MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)))
      (volume : Measure (∀ index, OriginalNonroot (d := d) two retained previous choice index)) :=
    ⟨split.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  have swap : MeasurePreserving
      (Prod.swap :
        (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
          MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data) ×
            MoleculeNonrootConfiguration d (terminal retained).data →
        MoleculeNonrootConfiguration d (terminal retained).data ×
          (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
            MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data))
      ((volume : Measure (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
          MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data)).prod
        (volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)))
      ((volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)).prod
        (volume : Measure (∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
          MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data))) :=
    Measure.measurePreserving_swap
  exact swap.comp (inverse.symm split.symm)

private def piecesToJoint :
    (∀ piece : PositiveCumulantLayerIndex ell.1, PieceNonroot (d := d) two retained previous included choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (terminal retained).data ×
        History two retained previous included choice full hd positive tau fA boundary :=
  (enumeratePieces two retained previous included choice).trans
    ((alignPieces two retained previous included choice).trans
      ((splitOriginalPieces two retained previous choice).trans
        ((MeasurableEquiv.refl _).prodCongr
          (fullSourcePiecesToHistory (ell := previousLayer two) choice full
            (previous_positive retained previous included) hd positive tau fA boundary))))

private theorem piecesToJoint_preserving :
    MeasurePreserving (piecesToJoint two retained previous included choice full hd positive tau fA boundary)
      (volume : Measure (∀ piece : PositiveCumulantLayerIndex ell.1,
        PieceNonroot (d := d) two retained previous included choice piece))
      ((volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)).prod
        (volume : Measure (History two retained previous included choice full hd positive tau fA boundary))) :=
  ((MeasurePreserving.id (volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data))).prod
    (measurePreserving_fullSourcePiecesToHistory (ell := previousLayer two) choice full
      (previous_positive retained previous included) hd positive tau fA boundary)).comp
    ((splitOriginalPieces_preserving two retained previous choice).comp
      ((alignPieces_preserving two retained previous included choice).comp
        (enumeratePieces_preserving two retained previous included choice)))

private theorem piecesToJoint_read
    (z : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PieceNonroot (d := d) two retained previous included choice piece) :
    piecesToJoint two retained previous included choice full hd positive tau fA boundary z =
      ((pieceIso two retained previous included choice none).nonrootConfigurationMeasurableEquiv d
          (z (fullErrorSourcePieceIndexEquiv (ell := ell) none)),
        fullSourcePiecesToHistory (ell := previousLayer two) choice full
          (previous_positive retained previous included) hd positive tau fA boundary
          (fun piece => (pieceIso two retained previous included choice (some piece)).nonrootConfigurationMeasurableEquiv d
            (z (fullErrorSourcePieceIndexEquiv (ell := ell) (some piece))))) := by
  rfl

private def rootLines : RootLine (terminal retained).data.layers ≃
    RootLine (whole two retained previous included choice).layers :=
  (pieceIso two retained previous included choice none).rootLineEquiv.trans
    ((Section15StructuralEngine.equation588TerminalRootLineEquivCandidateRootLines (S two retained previous included choice)).trans
      (Equiv.subtypeEquivRight (fun line => (whole two retained previous included choice).layers.mem_rootLines line)))

private def rootChart : MoleculeRootConfiguration d (terminal retained).data ≃ᵐ
    MoleculeRootConfiguration d (whole two retained previous included choice) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : RootLine (whole two retained previous included choice).layers => PhasePoint d)
    (rootLines two retained previous included choice)

private theorem rootChart_preserving :
    MeasurePreserving (rootChart (d := d) two retained previous included choice) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : RootLine (whole two retained previous included choice).layers => PhasePoint d)
    (rootLines two retained previous included choice)

private theorem rootChart_read
    (root : MoleculeRootConfiguration d (terminal retained).data)
    (line : RootLine (terminal retained).data.layers) :
    rootChart two retained previous included choice root
        (rootLines two retained previous included choice line) = root line :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : RootLine (whole two retained previous included choice).layers => PhasePoint d)
    (rootLines two retained previous included choice) root line

private theorem coordinates_read
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        PieceNonroot (d := d) two retained previous included choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole two retained previous included choice))
    (owners : ∀ z piece
      (line : NonrootLine ((S two retained previous included choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole two retained previous included choice).layers,
        target.1 = Section15StructuralEngine.equation588PieceLineToCandidateRaw (S two retained previous included choice) piece line.1 ∧
        coordinates z target = z piece line)
    (root : MoleculeRootConfiguration d (terminal retained).data)
    (z : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PieceNonroot (d := d) two retained previous included choice piece) :
    fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary
        (assembleMoleculeConfiguration Identity.equivFin
          (rootChart two retained previous included choice root, coordinates z)) =
      (root, piecesToJoint two retained previous included choice full hd positive tau fA boundary z) := by
  rw [piecesToJoint_read]
  apply Prod.ext
  · funext line
    change assembleMoleculeConfiguration Identity.equivFin
      (rootChart two retained previous included choice root, coordinates z)
      (Identity.equivFin (rootLines two retained previous included choice line).1) = root line
    rw [assembleMoleculeConfiguration_root_apply, rootChart_read]
  · apply Prod.ext
    · funext line
      let index := fullErrorSourcePieceIndexEquiv (ell := ell) none
      let named := (pieceIso two retained previous included choice none).nonrootLineEquiv line
      change assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained previous included choice root, coordinates z)
        (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
          (S two retained previous included choice) index named.1)) =
        (pieceIso two retained previous included choice none).nonrootConfigurationMeasurableEquiv d
          (z index) line
      rw [MoleculeDataIso.nonrootConfigurationMeasurableEquiv_apply]
      obtain ⟨target, same, read⟩ := owners z index named
      change assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained previous included choice root, coordinates z)
        (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
          (S two retained previous included choice) index named.1)) = z index named
      rw [← same, assembleMoleculeConfiguration_nonroot_apply, read]
    · rw [fullErrorSourceHistoryCoordinates_history_read]
      change fullSourcePiecesToHistory (ell := previousLayer two) choice full
          (previous_positive retained previous included) hd positive tau fA boundary _ =
        fullSourcePiecesToHistory (ell := previousLayer two) choice full
          (previous_positive retained previous included) hd positive tau fA boundary _
      congr 1
      funext piece line
      rw [MoleculeDataIso.nonrootConfigurationMeasurableEquiv_apply]
      let index := fullErrorSourcePieceIndexEquiv (ell := ell) (some piece)
      let named := (pieceIso two retained previous included choice (some piece)).nonrootLineEquiv line
      obtain ⟨target, same, read⟩ := owners z index named
      change assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained previous included choice root, coordinates z)
        (Identity.equivFin (Section15StructuralEngine.equation588PieceLineToCandidateRaw
          (S two retained previous included choice) index named.1)) = z index named
      rw [← same, assembleMoleculeConfiguration_nonroot_apply, read]

private def actualInput : Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ :=
  sourcePieceLiteralForestBirthInput (S two retained previous included choice)
    (fullErrorSourceInitialForest two retained previous included choice)
    (fullErrorSourceInitialForest_realizes two retained previous included choice)
    Identity.equivFin tau epsilon fA
    (fullErrorSourceInitialBoundary two retained previous included choice boundary)

private theorem history_integral_readback
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        PieceNonroot (d := d) two retained previous included choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole two retained previous included choice))
    (owners : ∀ z piece
      (line : NonrootLine ((S two retained previous included choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole two retained previous included choice).layers,
        target.1 = Section15StructuralEngine.equation588PieceLineToCandidateRaw (S two retained previous included choice) piece line.1 ∧
        coordinates z target = z piece line)
    (root : MoleculeRootConfiguration d (terminal retained).data) :
    (∫⁻ paired : MoleculeNonrootConfiguration d (terminal retained).data ×
        History two retained previous included choice full hd positive tau fA boundary,
      ENNReal.ofReal (fullErrorSourceGeometricHistoryKernel two retained previous included choice full
        hd positive tau fA boundary root paired)) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d
          ((S two retained previous included choice).pieces piece).1.data epsilon)) *
      ∫⁻ z : ∀ piece : PositiveCumulantLayerIndex ell.1,
          PieceNonroot (d := d) two retained previous included choice piece,
        ENNReal.ofReal (operatorProduct (S two retained previous included choice)
          (section5FullSourcePieceDeletion (S two retained previous included choice)
            (fullErrorSourceSequence_isFull two retained previous included choice full))
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (actualInput two retained previous included choice (epsilon := epsilon) tau fA boundary)
          (assembleMoleculeConfiguration Identity.equivFin
            (rootChart two retained previous included choice root, coordinates z))) := by
  let kernel : MoleculeRootConfiguration d (terminal retained).data →
      MoleculeNonrootConfiguration d (terminal retained).data ×
        History two retained previous included choice full hd positive tau fA boundary → ℝ :=
    fullErrorSourceGeometricHistoryKernel two retained previous included choice full hd positive tau fA boundary
  let integrand := fun z : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PieceNonroot (d := d) two retained previous included choice piece =>
    ENNReal.ofReal (operatorProduct (S two retained previous included choice)
      (section5FullSourcePieceDeletion (S two retained previous included choice)
        (fullErrorSourceSequence_isFull two retained previous included choice full))
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (actualInput two retained previous included choice (epsilon := epsilon) tau fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained previous included choice root, coordinates z)))
  let factor := ∏ piece : PositiveCumulantLayerIndex ell.1,
    associatedIntegralEpsilonFactor d ((S two retained previous included choice).pieces piece).1.data epsilon
  have factorNonnegative : 0 ≤ factor :=
    Finset.prod_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)
  have reindex := (piecesToJoint_preserving two retained previous included choice full hd positive tau fA boundary).lintegral_comp_emb
    (piecesToJoint two retained previous included choice full hd positive tau fA boundary).measurableEmbedding
    (fun paired => ENNReal.ofReal (kernel root paired))
  have pointwise (z : ∀ piece : PositiveCumulantLayerIndex ell.1,
      PieceNonroot (d := d) two retained previous included choice piece) :
      ENNReal.ofReal (kernel root
        (piecesToJoint two retained previous included choice full hd positive tau fA boundary z)) =
      ENNReal.ofReal factor * integrand z := by
    have read := fullErrorSource_geometricHistory_eq_operatorProduct two retained previous included choice full
      hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained previous included choice root, coordinates z))
    rw [coordinates_read two retained previous included choice full hd positive tau fA boundary
      coordinates owners root z] at read
    change kernel root (piecesToJoint two retained previous included choice full hd positive tau fA boundary z) = _ at read
    rw [read, ENNReal.ofReal_mul factorNonnegative]
    rfl
  change (∫⁻ paired : MoleculeNonrootConfiguration d (terminal retained).data ×
      History two retained previous included choice full hd positive tau fA boundary,
    ENNReal.ofReal (kernel root paired)
      ∂(volume : Measure (MoleculeNonrootConfiguration d (terminal retained).data)).prod
        (volume : Measure (History two retained previous included choice full hd positive tau fA boundary))) = _
  rw [← reindex]
  simp_rw [pointwise]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)

/-- The same appended structural whole-Q integral, at the original
exceptional terminal roots and with the original forest boundaries. -/
def fullErrorSourceWholeGeometricMajorant
    (root : MoleculeRootConfiguration d (terminal retained).data) : ℝ≥0∞ :=
  geometricUnsignedIntegral
    (section5FullSourceWholeDeletion (S two retained previous included choice)
      (fullErrorSourceSequence_isFull two retained previous included choice full))
    Identity.equivFin (by exact le_rfl) hd positive tau fA
    (fun link => fullErrorSourceInitialBoundary two retained previous included choice boundary
      (Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink (S two retained previous included choice) link))
    (rootChart two retained previous included choice root)

private theorem ae_geometricHistory_whole_majorant :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      (∫⁻ paired : MoleculeNonrootConfiguration d (terminal retained).data ×
          History two retained previous included choice full hd positive tau fA boundary,
        ENNReal.ofReal (fullErrorSourceGeometricHistoryKernel two retained previous included choice full
          hd positive tau fA boundary root paired)) ≤
        fullErrorSourceWholeGeometricMajorant two retained previous included choice full hd positive tau fA boundary root := by
  obtain ⟨coordinates, owners, _preserving, _factor, majorant⟩ :=
    geometricSourcePiece_literalForest_positive_majorant (S two retained previous included choice)
      (fullErrorSourceSequence_isFull two retained previous included choice full)
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
  filter_upwards [(rootChart_preserving (d := d) two retained previous included choice).quasiMeasurePreserving.ae majorant]
    with root good
  rw [history_integral_readback two retained previous included choice full hd positive tau fA boundary coordinates owners root]
  exact good (fullErrorSourceInitialForest two retained previous included choice)
    (fullErrorSourceInitialForest_realizes two retained previous included choice) fA
    (fullErrorSourceInitialBoundary two retained previous included choice boundary)

private def paperPrior
    (input : LabelConfiguration d previous × History two retained previous included choice full hd positive tau fA boundary) : ℝ :=
  paperHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included)
    hd positive tau fA boundary (ell.1 - 1) le_rfl
    (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (prior two previous choice) input.1, input.2)

private abbrev flow := fun initial => Definition317ActualGeometricDynamics.geometricTrajectory
  (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau initial tau.1
private abbrev weight := canonicalNativePaperWeight (fullErrorRetainedOneLayer retained)
  (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
  hd positive (parameters.definition57ParametersAt ell).Lambda (parameters.definition57ParametersAt ell).Gamma
  tau (fullErrorRetainedIndex retained)
private abbrev factor := fun point : PhasePoint d => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|

private def paperJoint (root : MoleculeRootConfiguration d (terminal retained).data)
    (paired : MoleculeNonrootConfiguration d (terminal retained).data ×
      History two retained previous included choice full hd positive tau fA boundary) : ℝ :=
  associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
    phaseFiberSumReal (flow retained hd positive tau)
      (fun initial => weight retained hd positive tau initial *
        sourceInput (terminal retained) previous included (factor (ell := ell) tau fA)
          (fun root => paperPrior two retained previous included choice full hd positive tau fA boundary (root, paired.2)) initial)
      (assembleMoleculeConfiguration Identity.equivFin (root, paired.1))

/-- The original terminal PAPER operator applied to its actual integrated
regular PAPER history, with the original epsilon factor and nonroot carrier. -/
def fullErrorSourcePaperHistoryIntegral
    (root : MoleculeRootConfiguration d (terminal retained).data) : ℝ :=
  associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d (terminal retained).data,
      phaseFiberSumReal (flow retained hd positive tau)
        (fun initial => weight retained hd positive tau initial *
          sourceInput (terminal retained) previous included (factor (ell := ell) tau fA)
            (fun previousConfig =>
              ∫ history : History two retained previous included choice full hd positive tau fA boundary,
                paperPrior two retained previous included choice full hd positive tau fA boundary
                  (previousConfig, history)) initial)
        (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))

/-- Genuine PAPER joint L1 and Fubini precede the bound by the SAME appended
whole Q. The full original prefix history, all epsilon factors, and the
original exceptional root carrier are retained; no geometric L1 premise is used. -/
theorem ae_fullErrorSourcePaperHistory_whole_majorant
    (small : epsilon ≤ 1)
    (prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1), 1 ≤ parameters.Lambda piece.1)
    (terminalCap : 1 ≤ parameters.Lambda ell.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 → Integrable (fA ((n : ℝ≥0) * tau.1)))
    (terminalFactorL1 : Integrable (fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1))) :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      Integrable (paperJoint two retained previous included choice full hd positive tau fA boundary root) ∧
      fullErrorSourcePaperHistoryIntegral two retained previous included choice full hd positive tau fA boundary root =
        (∫ paired, paperJoint two retained previous included choice full hd positive tau fA boundary root paired) ∧
      ENNReal.ofReal (fullErrorSourcePaperHistoryIntegral two retained previous included choice full
        hd positive tau fA boundary root) ≤
        fullErrorSourceWholeGeometricMajorant two retained previous included choice full hd positive tau fA boundary root := by
  have original := ae_fullErrorSource_joint_geometric_majorant two retained previous included choice full
    hd positive tau fA boundary small prefixCap terminalCap f0 finite initialL1 prefixFactorL1 terminalFactorL1
  filter_upwards [original, ae_geometricHistory_whole_majorant two retained previous included choice full
    hd positive tau fA boundary] with root paperLaw geometricLaw
  have sectionL1 : Integrable (paperJoint two retained previous included choice full hd positive tau fA boundary root) :=
    paperLaw.1
  have interchange : fullErrorSourcePaperHistoryIntegral two retained previous included choice full
      hd positive tau fA boundary root =
      ∫ paired, paperJoint two retained previous included choice full hd positive tau fA boundary root paired :=
    paperLaw.2.1
  refine ⟨sectionL1, interchange, ?_⟩
  rw [interchange]
  exact paperLaw.2.2.trans geometricLaw

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceGeometricIntegral
