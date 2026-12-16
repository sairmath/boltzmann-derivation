module

public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryRaw
public import Boltzmann.HardSphere.Section5InitialGainFullSourceHistoryCoordinates
public import Boltzmann.HardSphere.Section5FullErrorSourceGeometricProduct

/-!
# The actual exceptional history uses the existing volume coordinates

Only the terminal-versus-prefix enumeration is added. The corrected
regular prefix uses its proven piecesToHistory chart; the whole uses the
existing structural nonroot chart and original terminal-root equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryCoordinates
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5InitialGainFullSourceHistoryCoordinates Section5InitialGainErrorSource
open Section5InitialGainErrorHistoryRaw
open Section5FullErrorSourceGeometricProduct (fullErrorSourcePieceIndexEquiv)
open Section15StructuralEngine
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
private abbrev S := errorSourceSequence two retained previous included choice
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
  | none => exact top_piece two retained previous included choice
  | some piece => exact lower_piece two retained previous included choice piece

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
/-- All terminal coordinates and the original corrected prefix history,
read through the already proved prefix piece/history chart. -/
def errorSourceHistoryCoordinates
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    MoleculeRootConfiguration d (terminal retained).data ×
      (MoleculeNonrootConfiguration d (terminal retained).data ×
        History two retained previous included choice full hd positive tau fA boundary) :=
  (fun root => z (topRaw two retained previous included choice root.1).val,
    (fun line => z (topRaw two retained previous included choice line.1).val,
      fullSourcePiecesToHistory (ell := previousLayer two) choice full
        (previous_positive retained previous included) hd positive tau fA boundary
        (fun piece line => z (lowerRaw two retained previous included choice piece line.1).val)))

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

def piecesToJoint :
    (∀ piece : PositiveCumulantLayerIndex ell.1, PieceNonroot (d := d) two retained previous included choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (terminal retained).data ×
        History two retained previous included choice full hd positive tau fA boundary :=
  (enumeratePieces two retained previous included choice).trans
    ((alignPieces two retained previous included choice).trans
      ((splitOriginalPieces two retained previous choice).trans
        ((MeasurableEquiv.refl _).prodCongr
          (fullSourcePiecesToHistory (ell := previousLayer two) choice full
            (previous_positive retained previous included) hd positive tau fA boundary))))

theorem piecesToJoint_preserving :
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

theorem piecesToJoint_read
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

def rootChart : MoleculeRootConfiguration d (terminal retained).data ≃ᵐ
    MoleculeRootConfiguration d (whole two retained previous included choice) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : RootLine (whole two retained previous included choice).layers => PhasePoint d)
    (rootLines two retained previous included choice)

theorem rootChart_preserving :
    MeasurePreserving (rootChart (d := d) two retained previous included choice) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : RootLine (whole two retained previous included choice).layers => PhasePoint d)
    (rootLines two retained previous included choice)

theorem rootChart_read
    (root : MoleculeRootConfiguration d (terminal retained).data)
    (line : RootLine (terminal retained).data.layers) :
    rootChart two retained previous included choice root
        (rootLines two retained previous included choice line) = root line :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : RootLine (whole two retained previous included choice).layers => PhasePoint d)
    (rootLines two retained previous included choice) root line

theorem coordinates_read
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
    errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary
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
    · change fullSourcePiecesToHistory (ell := previousLayer two) choice full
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


end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryCoordinates
