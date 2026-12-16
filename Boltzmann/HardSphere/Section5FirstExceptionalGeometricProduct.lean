module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalPositiveIntegral
public import Boltzmann.HardSphere.Section5GeometricOperatorReadback
public import Boltzmann.HardSphere.Section5GeometricCSourceWeight

/-!
# The first exceptional source in the original geometric piece product

At the literal first layer the structural source has one actual piece.
The existing raw-fiber readback identifies the complete piece product with
the original marked source input and literal forest. The existing nonroot
coordinate map and one-point product volume then give the SAME whole-Q
majorant. No geometric measurability or finite-integral premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5FirstExceptionalGeometricProduct

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5GeometricSourceStages Section5GeometricPieceOperators
open Section5GeometricOperatorReadback Section5GeometricOperatorProduct
open Section5SourcePieceForestIntegral Section5ExceptionalTerminalPositiveIntegral
open Section5GeometricCSourceWeight Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H) (first : ell.1 = 1)

private abbrev piece := equation588FirstPositiveLayer ell
private abbrev localMolecule := (sequence.pieces (piece (ell := ell))).1
private abbrev whole := equation588CandidateMoleculeData sequence

private abbrev pieceUnique : Unique (PositiveCumulantLayerIndex ell.1) where
  default := piece
  uniq other := by
    apply Subtype.ext
    have bounds := Finset.mem_Icc.mp other.2
    change other.1 = 1
    omega

private def rootEquiv : RootLine (localMolecule sequence).data.layers ≃ RootLine (whole sequence).layers :=
  (equation588RootLineEquivCandidateLinesCrossingAt sequence piece).trans
    (Equiv.subtypeEquivRight (fun line => by
      have top : equation588CandidatePieceLayer (ell := ell) piece = (whole sequence).layers.bounds.top := by
        apply Subtype.ext
        exact first.symm
      change line ∈ (whole sequence).layers.linesCrossingAt
        (equation588CandidatePieceLayer (ell := ell) piece) ↔ (whole sequence).layers.IsRootLine line
      rw [top, LayerData.linesCrossingAt_top_eq_rootLines]
      exact (whole sequence).layers.mem_rootLines line))

/-- Actual first-piece native root coordinates, transported to the SAME
whole candidate by the proved terminal root-line equivalence. -/
def firstRootCoordinates {d : ℕ} :
    MoleculeRootConfiguration d (localMolecule sequence).data ≃ᵐ MoleculeRootConfiguration d (whole sequence) :=
  MeasurableEquiv.piCongrLeft (fun _ : RootLine (whole sequence).layers => PhasePoint d)
    (rootEquiv sequence first)

private theorem roots_preserving (d : ℕ) :
    MeasurePreserving (firstRootCoordinates sequence first (d := d))
      (volume : Measure (MoleculeRootConfiguration d (localMolecule sequence).data))
      (volume : Measure (MoleculeRootConfiguration d (whole sequence))) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : RootLine (whole sequence).layers => PhasePoint d) (rootEquiv sequence first)

private theorem roots_read {d : ℕ}
    (root : MoleculeRootConfiguration d (localMolecule sequence).data)
    (line : RootLine (localMolecule sequence).data.layers) :
    firstRootCoordinates sequence first root (rootEquiv sequence first line) = root line :=
  MeasurableEquiv.piCongrLeft_apply_apply (rootEquiv sequence first)
    (β := fun _ : RootLine (whole sequence).layers => PhasePoint d) root line

private abbrev embedding := pieceEmbedding sequence piece Identity.equivFin Identity.equivFin
private abbrev project {d : ℕ} (z : Configuration d (whole sequence).incidence.lineCount) :=
  fun particle => z (embedding sequence particle)

private theorem insert_read {d : ℕ}
    (localInput : Configuration d (localMolecule sequence).data.incidence.lineCount)
    (z : Configuration d (whole sequence).incidence.lineCount)
    (line : (localMolecule sequence).data.incidence.Line) :
    insertConfiguration (embedding sequence) localInput z
        (Identity.equivFin (equation588PieceLineToCandidateRaw sequence piece line)) = localInput line.val := by
  change insertConfiguration (embedding sequence) localInput z (embedding sequence line.val) = _
  rw [insertConfiguration, dite_eq_left ⟨line.val, rfl⟩]
  exact congrArg localInput
    ((Equiv.ofInjective (embedding sequence) (embedding sequence).injective).symm_apply_apply line.val)

private theorem previousIncluded : sequence.roots (equation588ZeroRootIndex ell) ⊆
    (localMolecule sequence).labels.labelSet := by
  rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
  exact sequence.previousRoot_subset_labelSet piece

private def previousLine (label : {label : ℕ // label ∈ sequence.roots (equation588ZeroRootIndex ell)}) :
    (localMolecule sequence).data.incidence.Line :=
  (((localMolecule sequence).labels.linesLabeledByEquiv
    (sequence.roots (equation588ZeroRootIndex ell)) (previousIncluded sequence)).symm label).1

variable (forest : Equation571InitialForestSummand (sequence.roots (equation588ZeroRootIndex ell)))
  (realizes : forest.Realizes (localMolecule sequence))

private def linkBoundary (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    (localMolecule sequence).data.incidence.Link → InitialLinkBoundaryConvention :=
  fun link => boundary ((forest.linkEquivOfRealizes (localMolecule sequence) realizes).symm link)

private theorem forest_vertex (label : {label : ℕ // label ∈ sequence.roots (equation588ZeroRootIndex ell)}) :
    (forest.vertexEmbeddingOfRealizes (localMolecule sequence) realizes
      (equation588Piece_singleLayerAt sequence piece).1 label).1 = previousLine sequence label := by
  apply (localMolecule sequence).labels.injective
  exact (forest.vertexEmbeddingOfRealizes_label (localMolecule sequence) realizes
    (equation588Piece_singleLayerAt sequence piece).1 label).trans
      ((localMolecule sequence).labels.linesLabeledByEquiv_symm_label _ (previousIncluded sequence) label).symm

private theorem tensor_read {d : ℕ} (fA : PhasePoint d → ℝ)
    (localInput : Configuration d (localMolecule sequence).data.incidence.lineCount) :
    (∏ line : {line : (localMolecule sequence).data.incidence.Line //
      (localMolecule sequence).labels line ∉ sequence.roots (equation588ZeroRootIndex ell)},
        fA (localInput line.1.val)) =
      ∏ line : (localMolecule sequence).data.incidence.Line,
        if (localMolecule sequence).labels line ∈ sequence.roots (equation588ZeroRootIndex ell) then 1
        else fA (localInput line.val) := by
  symm
  let selected := fun line : (localMolecule sequence).data.incidence.Line =>
    (localMolecule sequence).labels line ∈ sequence.roots (equation588ZeroRootIndex ell)
  let value := fun line : (localMolecule sequence).data.incidence.Line =>
    if selected line then (1 : ℝ) else fA (localInput line.val)
  change (∏ line, value line) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype selected value]
  have selectedOne : (∏ line : {line // selected line}, value line.1) = 1 :=
    Finset.prod_eq_one (fun line _ => ite_eq_left line.2)
  rw [selectedOne, one_mul]
  exact Finset.prod_congr rfl (fun line _ => ite_eq_right line.2)

include first in
private theorem literalInput_insert {d : ℕ} (tau : PositiveLayerWidth) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d) (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (localInput : Configuration d (localMolecule sequence).data.incidence.lineCount)
    (z : Configuration d (whole sequence).incidence.lineCount) :
    sourcePieceLiteralForestBirthInput sequence forest realizes Identity.equivFin tau epsilon fA
      (linkBoundary sequence forest realizes boundary)
      (insertConfiguration (embedding sequence) localInput z) =
    sourceInput (localMolecule sequence) (sequence.roots (equation588ZeroRootIndex ell))
      (previousIncluded sequence) (fun point => |fA 0 point|)
      (initialForestInput forest epsilon fA boundary) localInput := by
  letI := pieceUnique (ell := ell) first
  have birthRead :
      (∏ index : PositiveCumulantLayerIndex ell.1,
        ∏ line : {line : (sequence.pieces index).1.data.incidence.Line //
          (sequence.pieces index).1.labels line ∉ sequence.roots (equation587PreviousRootIndex index)},
          |fA (((index.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (insertConfiguration (embedding sequence) localInput z
              (Identity.equivFin (equation588PieceLineToCandidateRaw sequence index line.1)))|) =
        ∏ line : {line : (localMolecule sequence).data.incidence.Line //
          (localMolecule sequence).labels line ∉ sequence.roots (equation588ZeroRootIndex ell)},
          |fA 0 (localInput line.1.val)| := by
    rw [Fintype.prod_unique]
    have default_eq : (default : PositiveCumulantLayerIndex ell.1) = piece := Subsingleton.elim _ _
    rw [default_eq]
    have timeZero : (((((piece (ell := ell)).1 - 1 : ℕ) : ℝ≥0)) * tau.1) = 0 := by
      rw [equation588FirstPositiveLayer_value]
      norm_num
    rw [timeZero, equation588PreviousRootIndex_first_eq_zeroRootIndex]
    exact Finset.prod_congr rfl (fun line _ =>
      congrArg (fun point => |fA 0 point|) (insert_read sequence localInput z line.1))
  have forestRead :
      (fun vertex => insertConfiguration (embedding sequence) localInput z
        (Identity.equivFin (equation588FirstPieceLineToCandidateRaw sequence
          (forest.vertexEmbeddingOfRealizes (localMolecule sequence) realizes
            (equation588Piece_singleLayerAt sequence piece).1 vertex).1))) =
        fun vertex => localInput (previousLine sequence vertex).val := by
    funext vertex
    change insertConfiguration (embedding sequence) localInput z
      (Identity.equivFin (equation588PieceLineToCandidateRaw sequence piece _)) = _
    rw [insert_read, forest_vertex]
  unfold sourcePieceLiteralForestBirthInput
  dsimp only
  rw [birthRead, forestRead]
  simp only [insert_read, linkBoundary, Equiv.symm_apply_apply]
  have previousRead : (fun vertex => localInput
      ((((localMolecule sequence).labels.linesLabeledByEquiv
        (sequence.roots (equation588ZeroRootIndex ell)) (previousIncluded sequence)).symm vertex).1.val)) =
        fun vertex => localInput (previousLine sequence vertex).val := rfl
  unfold sourceInput initialForestInput
  rw [previousRead]
  let forestTerm : ℝ := ∏ edge : forest.Edge,
    initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance
        (fun vertex => localInput (previousLine sequence vertex).val) edge.1)
  let initialTerm : ℝ := ∏ label : {label : ℕ // label ∈ sequence.roots (equation588ZeroRootIndex ell)},
    |fA 0 (localInput (previousLine sequence label).val)|
  let bornTerm : ℝ := ∏ line : {line : (localMolecule sequence).data.incidence.Line //
    (localMolecule sequence).labels line ∉ sequence.roots (equation588ZeroRootIndex ell)},
      |fA 0 (localInput line.1.val)|
  let tensorTerm : ℝ := ∏ line : (localMolecule sequence).data.incidence.Line,
    if (localMolecule sequence).labels line ∈ sequence.roots (equation588ZeroRootIndex ell) then 1
    else |fA 0 (localInput line.val)|
  have tensor : bornTerm = tensorTerm := tensor_read sequence (fun point => |fA 0 point|) localInput
  change forestTerm * (bornTerm * initialTerm) = tensorTerm * (initialTerm * forestTerm)
  rw [tensor]
  ring

include first in
private theorem product_readback
    (deleted : ∀ index, AllODeletedCMolecule (sequence.pieces index).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (output : Configuration d (whole sequence).incidence.lineCount) :
    operatorProduct sequence deleted Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (sourcePieceLiteralForestBirthInput sequence forest realizes Identity.equivFin tau epsilon fA
        (linkBoundary sequence forest realizes boundary)) output =
    geometricUnsignedOperator (deleted piece) Identity.equivFin hd positive tau
      (sourceInput (localMolecule sequence) (sequence.roots (equation588ZeroRootIndex ell))
        (previousIncluded sequence) (fun point => |fA 0 point|)
        (initialForestInput forest epsilon fA boundary)) (project sequence output) := by
  have productOne : operatorProduct sequence deleted Identity.equivFin (fun _ => Identity.equivFin)
      hd positive tau =
      pieceUnsignedOperator sequence piece (deleted piece) Identity.equivFin Identity.equivFin hd positive tau := by
    funext density z
    rcases ell with ⟨level, levelGood⟩
    change level = 1 at first
    subst level
    rfl
  rw [productOne, pieceUnsignedOperator_readback]
  congr 1
  funext localInput
  exact literalInput_insert sequence first forest realizes tau epsilon fA boundary localInput output

private theorem project_assemble
    {d : ℕ}
    (coordinates : (∀ index : PositiveCumulantLayerIndex ell.1,
        MoleculeNonrootConfiguration d (sequence.pieces index).1.data) ≃ᵐ
      MoleculeNonrootConfiguration d (whole sequence))
    (owners : ∀ z index (line : NonrootLine (sequence.pieces index).1.data.layers),
      ∃ target : NonrootLine (whole sequence).layers,
        target.1 = equation588PieceLineToCandidateRaw sequence index line.1 ∧ coordinates z target = z index line)
    (root : MoleculeRootConfiguration d (localMolecule sequence).data)
    (z : ∀ index : PositiveCumulantLayerIndex ell.1, MoleculeNonrootConfiguration d (sequence.pieces index).1.data) :
    project sequence (assembleMoleculeConfiguration Identity.equivFin
      (firstRootCoordinates sequence first root, coordinates z)) =
      assembleMoleculeConfiguration Identity.equivFin (root, z piece) := by
  funext particle
  let line : (localMolecule sequence).data.incidence.Line := ⟨particle⟩
  by_cases rooted : (localMolecule sequence).data.layers.IsRootLine line
  · change assembleMoleculeConfiguration Identity.equivFin
      (firstRootCoordinates sequence first root, coordinates z)
      (Identity.equivFin (rootEquiv sequence first ⟨line, rooted⟩).1) = _
    rw [assembleMoleculeConfiguration_root_apply, roots_read]
    exact (assembleMoleculeConfiguration_root_apply Identity.equivFin root (z piece) ⟨line, rooted⟩).symm
  · obtain ⟨target, named, read⟩ := owners z piece ⟨line, rooted⟩
    change assembleMoleculeConfiguration Identity.equivFin
      (firstRootCoordinates sequence first root, coordinates z)
      (Identity.equivFin (equation588PieceLineToCandidateRaw sequence piece line)) = _
    rw [← named, assembleMoleculeConfiguration_nonroot_apply, read]
    exact (assembleMoleculeConfiguration_nonroot_apply Identity.equivFin root (z piece) ⟨line, rooted⟩).symm

/-- The literal first-layer source row is bounded by the existing SAME
whole-candidate geometric Q integral. This applies to the actual first
exceptional sequence: only fullness and its original realized forest enter.
All root/nonroot volumes, birth time zero, and forest-edge boundaries are
read back before the positive integral comparison. -/
theorem ae_firstLayer_sourceIntegral_whole_majorant
    (full : ∀ index, (sequence.pieces index).1.data.IsFull)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ root : MoleculeRootConfiguration d (localMolecule sequence).data ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d) (boundary : forest.Edge → InitialLinkBoundaryConvention),
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (localMolecule sequence).data epsilon) *
        (∫⁻ nonroot : MoleculeNonrootConfiguration d (localMolecule sequence).data,
          ENNReal.ofReal (geometricUnsignedOperator (section5FullSourcePieceDeletion sequence full piece)
            Identity.equivFin hd positive tau
            (sourceInput (localMolecule sequence) (sequence.roots (equation588ZeroRootIndex ell))
              (previousIncluded sequence) (fun point => |fA 0 point|)
              (initialForestInput forest epsilon fA boundary))
            (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))) ≤
      geometricUnsignedIntegral (section5FullSourceWholeDeletion sequence full) Identity.equivFin (by exact le_rfl)
        hd positive tau fA
        (fun link => linkBoundary sequence forest realizes boundary
          (equation588CandidateRawLinkEquivFirstPieceLink sequence link))
        (firstRootCoordinates sequence first root) := by
  letI := pieceUnique (ell := ell) first
  obtain ⟨coordinates, owners, preserving, factor, majorant⟩ :=
    geometricSourcePiece_literalForest_positive_majorant sequence full Identity.equivFin
      (fun _ => Identity.equivFin) hd positive tau
  filter_upwards [(roots_preserving sequence first d).quasiMeasurePreserving.ae majorant]
    with root good
  intro fA boundary
  have bound := good forest realizes fA (linkBoundary sequence forest realizes boundary)
  have integrand (z : ∀ index : PositiveCumulantLayerIndex ell.1,
      MoleculeNonrootConfiguration d (sequence.pieces index).1.data) :=
    product_readback sequence first forest realizes
      (section5FullSourcePieceDeletion sequence full) hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin
        (firstRootCoordinates sequence first root, coordinates z))
  simp_rw [project_assemble sequence first coordinates owners root] at integrand
  simp_rw [integrand] at bound
  have singleVolume := volume_preserving_piUnique
    (fun index : PositiveCumulantLayerIndex ell.1 => MoleculeNonrootConfiguration d (sequence.pieces index).1.data)
  let localTerm : MoleculeNonrootConfiguration d (localMolecule sequence).data → ℝ≥0∞ :=
    fun nonroot => ENNReal.ofReal (geometricUnsignedOperator
      (section5FullSourcePieceDeletion sequence full piece) Identity.equivFin hd positive tau
      (sourceInput (localMolecule sequence) (sequence.roots (equation588ZeroRootIndex ell))
        (previousIncluded sequence) (fun point => |fA 0 point|) (initialForestInput forest epsilon fA boundary))
      (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)))
  have integralRead :
      (∫⁻ z : ∀ index : PositiveCumulantLayerIndex ell.1,
        MoleculeNonrootConfiguration d (sequence.pieces index).1.data, localTerm (z piece)) =
      ∫⁻ nonroot : MoleculeNonrootConfiguration d (localMolecule sequence).data, localTerm nonroot :=
    singleVolume.lintegral_comp_emb
      (MeasurableEquiv.piUnique
        (fun index : PositiveCumulantLayerIndex ell.1 =>
          MoleculeNonrootConfiguration d (sequence.pieces index).1.data)).measurableEmbedding localTerm
  simp only [Fintype.prod_unique] at bound
  change ENNReal.ofReal (associatedIntegralEpsilonFactor d (localMolecule sequence).data epsilon) *
    (∫⁻ z : ∀ index : PositiveCumulantLayerIndex ell.1,
      MoleculeNonrootConfiguration d (sequence.pieces index).1.data, localTerm (z piece)) ≤ _ at bound
  rw [integralRead] at bound
  exact bound

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5FirstExceptionalGeometricProduct
