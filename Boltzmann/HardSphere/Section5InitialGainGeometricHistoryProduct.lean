module

public import Boltzmann.HardSphere.Section5InitialGainPaperHistoryGeometricReadback
public import Boltzmann.HardSphere.Section5InitialGainSourceDecoration
public import Boltzmann.HardSphere.Section5StructuralSpliceInitialForestWeight
public import Boltzmann.HardSphere.Section5StructuralSpliceInputDensity
public import Boltzmann.HardSphere.Section5GeometricOperatorReadback
public import Boltzmann.HardSphere.Section5SourcePieceUnsignedQIntegral

/-!
# Corrected full-source history in the same native geometric product

Only the finite original coordinate readback is adapted to the corrected
source carrier. The physical piece operator, structural splice and birth
readers remain the existing ones. The exact zero input is the real whole
initial-link/birth input times the actual decorated gain scalar, once.
No source with isolated vertices is coerced into the old source carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainGeometricHistoryProduct

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5InitialGainRecursiveSource
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainPaperHistoryGeometricReadback Section5InitialGainForestWeight
open Section15StructuralEngine Section5SpliceWeight Section5SourcePieceUnsignedQIntegral
open Section5GeometricSourceStages Section5GeometricPieceOperators Section5GeometricOperatorReadback
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) ell.1 H)

private abbrev source := sequence (normalizedSections parameters) choice
private abbrev structural := Section15StructuralSequence.ofRegular (source choice)
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData (structural choice)
private abbrev marked (piece : PositiveCumulantLayerIndex ell.1) :=
  equation587PieceMarked (source choice) piece
private abbrev raw (piece : PositiveCumulantLayerIndex ell.1) :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (structural choice) piece
private abbrev embedding (piece : PositiveCumulantLayerIndex ell.1) :=
  pieceEmbedding (structural choice) piece Identity.equivFin Identity.equivFin
private def rootIndex (n : ℕ) (bounded : n ≤ ell.1) : CumulantLayerIndex ell.1 :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩
private def pieceIndex (n : ℕ) (bounded : n + 1 ≤ ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩

private def project {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    Configuration d ((source choice).pieces piece).1.data.incidence.lineCount :=
  fun particle => z ((raw choice piece ⟨particle⟩).val)

private def insert {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (localInput : Configuration d ((source choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount) :
    Configuration d (whole choice).incidence.lineCount :=
  insertConfiguration (embedding choice piece) localInput z

private theorem insert_on {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (localInput : Configuration d ((source choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount)
    (line : ((source choice).pieces piece).1.data.incidence.Line) :
    insert choice piece localInput z (raw choice piece line).val = localInput line.val := by
  change insertConfiguration (embedding choice piece) localInput z
    (embedding choice piece line.val) = localInput line.val
  rw [insertConfiguration, dite_eq_left ⟨line.val, rfl⟩]
  exact congrArg localInput
    ((Equiv.ofInjective (embedding choice piece) (embedding choice piece).injective).symm_apply_apply line.val)

private theorem project_insert {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (localInput : Configuration d ((source choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount) :
    project choice piece (insert choice piece localInput z) = localInput := by
  funext particle
  exact insert_on choice piece localInput z ⟨particle⟩

private theorem nonroot_absent_later
    (earlier later : PositiveCumulantLayerIndex ell.1) (ordered : earlier.1 < later.1)
    (line : NonrootLine ((source choice).pieces earlier).1.data.layers) :
    (raw choice earlier line.1).val ∉ Set.range (embedding choice later) := by
  rintro ⟨particle, named⟩
  have same : raw choice later ⟨particle⟩ = raw choice earlier line.1 :=
    Identity.equivFin.injective named
  let layers := (whole choice).layers
  have atEarlier := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt (structural choice) earlier line.1
  have atLater := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt (structural choice) later ⟨particle⟩
  change layers.LineOccursAt (raw choice later ⟨particle⟩)
    (Section15StructuralEngine.equation588CandidatePieceLayer later) at atLater
  rw [same] at atLater
  have occursOld := (layers.lineOccursAt_iff_endpointIndex _ _).mp atEarlier
  have occursNew := (layers.lineOccursAt_iff_endpointIndex _ _).mp atLater
  apply line.2
  apply (Section15StructuralEngine.equation588PieceLineToCandidateRaw_crosses_iff_isRoot (structural choice) earlier line.1).mp
  apply (layers.lineCrossesAt_iff_endpointIndex _ _).mpr
  refine ⟨occursOld.1, ?_⟩
  change earlier.1 + 1 ≤ (layers.finishLayer (raw choice earlier line.1)).endpointIndex
  have endBound : later.1 ≤ (layers.finishLayer (raw choice earlier line.1)).endpointIndex := occursNew.2
  omega

private theorem future_birth_absent
    (current later : PositiveCumulantLayerIndex ell.1) (ordered : current.1 < later.1)
    (line : ((source choice).pieces later).1.data.incidence.Line)
    (born : ((source choice).pieces later).1.labels line ∉
      (source choice).roots (equation587PreviousRootIndex later)) :
    (raw choice later line).val ∉ Set.range (embedding choice current) := by
  rintro ⟨particle, named⟩
  have same : raw choice current ⟨particle⟩ = raw choice later line :=
    Identity.equivFin.injective named
  have occurring := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt (structural choice) current ⟨particle⟩
  change (whole choice).layers.LineOccursAt (raw choice current ⟨particle⟩)
    (Section15StructuralEngine.equation588CandidatePieceLayer current) at occurring
  rw [same] at occurring
  have birth := Section5SpliceDensity.structuralRetainedPiece_startLayer (structural choice) later line born
  have startsBefore : ((whole choice).layers.startLayer (raw choice later line)).1 ≤ current.1 := occurring.1
  change ((whole choice).layers.startLayer (raw choice later line)).1 = later.1 at birth
  omega

private def rootNames (piece : PositiveCumulantLayerIndex ell.1) :
    RootLine ((source choice).pieces piece).1.data.layers ≃
      {label : ℕ // label ∈ (source choice).roots (equation587CurrentRootIndex piece)} :=
  (LineLabeling.rootLineEquivRootLabelSet ((source choice).pieces piece).1).trans
    (Equiv.subtypeEquivRight (fun label => by rw [(source choice).piece_rootLabelSet_eq piece]))

private def currentRead {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    LabelConfiguration d ((source choice).roots (equation587CurrentRootIndex piece)) :=
  fun label => z (raw choice piece ((rootNames choice piece).symm label).1).val

private def nonrootRead {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    MoleculeNonrootConfiguration d ((source choice).pieces piece).1.data :=
  fun line => z (raw choice piece line.1).val

private theorem project_assemble {d : ℕ} (piece : PositiveCumulantLayerIndex ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d (marked choice piece) (currentRead choice piece z),
        nonrootRead choice piece z) = project choice piece z := by
  funext particle
  let line : ((source choice).pieces piece).1.data.incidence.Line := ⟨particle⟩
  by_cases rooted : ((source choice).pieces piece).1.data.layers.IsRootLine line
  · have read := assembleMoleculeConfiguration_root_apply Identity.equivFin
      (definition514RootConfigurationOfLabels d (marked choice piece) (currentRead choice piece z))
      (nonrootRead choice piece z) ⟨line, rooted⟩
    refine read.trans ?_
    change z (raw choice piece ((rootNames choice piece).symm
      (rootNames choice piece ⟨line, rooted⟩)).1).val = z (raw choice piece line).val
    rw [Equiv.symm_apply_apply]
  · exact assembleMoleculeConfiguration_nonroot_apply Identity.equivFin
      (definition514RootConfigurationOfLabels d (marked choice piece) (currentRead choice piece z))
      (nonrootRead choice piece z) ⟨line, rooted⟩

private theorem currentRead_insert {d : ℕ}
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (localInput : Configuration d ((source choice).pieces next).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount)
    (label : {label : ℕ // label ∈ (source choice).roots (equation587CurrentRootIndex current)}) :
    currentRead choice current (insert choice next localInput z) label =
      definition514MarkedLabelConfigurationOfFull d (marked choice next) localInput
        ⟨label.1, by
          change label.1 ∈ (source choice).roots (equation587PreviousRootIndex next)
          rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
          exact label.2⟩ := by
  let line := (rootNames choice current).symm label
  let matched := (source choice).interfaceLineEquiv current next adjacent line
  let previousLabel : {label : ℕ // label ∈ (marked choice next).previousLabels} :=
    ⟨label.1, by
      change label.1 ∈ (source choice).roots (equation587PreviousRootIndex next)
      rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
      exact label.2⟩
  have lineLabel : ((source choice).pieces current).1.labels line.1 = label.1 :=
    congrArg Subtype.val ((rootNames choice current).apply_symm_apply label)
  have matchedLabel : ((source choice).pieces next).1.labels matched.1 = label.1 :=
    ((source choice).interfaceLineEquiv_label current next adjacent line).trans lineLabel
  have sameLine : matched.1 = definition514MarkedLineOfPreviousLabel (marked choice next) previousLabel :=
    ((source choice).pieces next).1.labels.injective
      (matchedLabel.trans (definition514MarkedLineOfPreviousLabel_label (marked choice next) previousLabel).symm)
  have sameRaw : raw choice current line.1 = raw choice next matched.1 :=
    congrArg (Section15StructuralEngine.equation588PushoutLineEquivIdentity (structural choice))
      (Section15StructuralEngine.equation588PushoutLineMk_interface_eq (structural choice) current next adjacent line)
  change insert choice next localInput z (raw choice current line.1).val = _
  rw [sameRaw, insert_on, sameLine]
  rfl

variable (full : ∀ piece, ((source choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History (n : ℕ) (bounded : n ≤ ell.1) :=
  historyCarrier (geometricHistoryKernel choice full positiveH hd positive tau fA boundary n bounded)

private def historyRead : (n : ℕ) → (bounded : n ≤ ell.1) →
    Configuration d (whole choice).incidence.lineCount →
      History choice full positiveH hd positive tau fA boundary n bounded
  | 0, _ => fun _ => PUnit.unit
  | n + 1, bounded => fun z =>
      (nonrootRead choice (pieceIndex n bounded) z,
        historyRead n ((Nat.le_succ n).trans bounded) z)

private def rootRead : (n : ℕ) → (bounded : n ≤ ell.1) →
    Configuration d (whole choice).incidence.lineCount →
      LabelConfiguration d ((source choice).roots (rootIndex n bounded))
  | 0, _ => fun z => definition514MarkedLabelConfigurationOfFull d
      (marked choice (equation588FirstPositiveLayer ell)) (project choice (equation588FirstPositiveLayer ell) z)
  | n + 1, bounded => currentRead choice (pieceIndex n bounded)

private theorem historyRead_insert (n : ℕ) (bounded : n ≤ ell.1)
    (later : PositiveCumulantLayerIndex ell.1) (ordered : n < later.1)
    (localInput : Configuration d ((source choice).pieces later).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount) :
    historyRead choice full positiveH hd positive tau fA boundary n bounded
        (insert choice later localInput z) =
      historyRead choice full positiveH hd positive tau fA boundary n bounded z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Prod.ext
      · funext line
        exact dite_eq_right (nonroot_absent_later choice (pieceIndex n bounded) later ordered line)
      · exact ih ((Nat.le_succ n).trans bounded) (Nat.lt_trans (Nat.lt_succ_self n) ordered)

private theorem rootRead_insert (n : ℕ) (bounded : n + 1 ≤ ell.1)
    (localInput : Configuration d ((source choice).pieces (pieceIndex n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount) :
    rootRead choice n ((Nat.le_succ n).trans bounded) (insert choice (pieceIndex n bounded) localInput z) =
      definition514MarkedLabelConfigurationOfFull d (marked choice (pieceIndex n bounded)) localInput := by
  cases n with
  | zero =>
      change definition514MarkedLabelConfigurationOfFull d (marked choice (pieceIndex 0 bounded))
        (project choice (pieceIndex 0 bounded) (insert choice (pieceIndex 0 bounded) localInput z)) = _
      rw [project_insert]
  | succ n =>
      funext label
      exact currentRead_insert choice (pieceIndex n ((Nat.le_succ (n + 1)).trans bounded))
        (pieceIndex (n + 1) bounded) rfl localInput z label

private def birthFactor (piece : PositiveCumulantLayerIndex ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) : ℝ :=
  ∏ line : {line : ((source choice).pieces piece).1.data.incidence.Line //
      ((source choice).pieces piece).1.labels line ∉ (source choice).roots (equation587PreviousRootIndex piece)},
    |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) (z (raw choice piece line.1).val)|

private def futureFactor (n : ℕ) (z : Configuration d (whole choice).incidence.lineCount) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex ell.1, if n < piece.1 then birthFactor choice tau fA piece z else 1

private theorem futureFactor_insert (n : ℕ) (bounded : n + 1 ≤ ell.1)
    (localInput : Configuration d ((source choice).pieces (pieceIndex n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount) :
    futureFactor choice tau fA (n + 1) (insert choice (pieceIndex n bounded) localInput z) =
      futureFactor choice tau fA (n + 1) z := by
  apply Finset.prod_congr rfl
  intro later _
  by_cases after : n + 1 < later.1
  · rw [ite_eq_left after, ite_eq_left after]
    apply Finset.prod_congr rfl
    intro line _
    have unchanged : insert choice (pieceIndex n bounded) localInput z (raw choice later line.1).val =
        z (raw choice later line.1).val :=
      dite_eq_right (future_birth_absent choice (pieceIndex n bounded) later after line.1 line.2)
    rw [unchanged]
  · rw [ite_eq_right after, ite_eq_right after]

private theorem futureFactor_step (n : ℕ) (bounded : n + 1 ≤ ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    futureFactor choice tau fA n z = birthFactor choice tau fA (pieceIndex n bounded) z *
      futureFactor choice tau fA (n + 1) z := by
  have each (piece : PositiveCumulantLayerIndex ell.1) :
      (if n < piece.1 then birthFactor choice tau fA piece z else 1) =
        (if piece = pieceIndex n bounded then birthFactor choice tau fA (pieceIndex n bounded) z else 1) *
          (if n + 1 < piece.1 then birthFactor choice tau fA piece z else 1) := by
    by_cases same : piece = pieceIndex n bounded
    · subst piece
      simp only [pieceIndex, Nat.lt_succ_self, lt_self_iff_false, ↓reduceIte, mul_one]
    · have different : piece.1 ≠ n + 1 := fun eq => same (Subtype.ext eq)
      rw [ite_eq_right same, one_mul]
      have conditions : n < piece.1 ↔ n + 1 < piece.1 := by omega
      by_cases active : n < piece.1
      · rw [ite_eq_left active, ite_eq_left (conditions.mp active)]
      · rw [ite_eq_right active, ite_eq_right (fun after => active (conditions.mpr after))]
  unfold futureFactor
  rw [Finset.prod_congr rfl (fun piece _ => each piece), Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

private def epsilonPrefix (epsilon : ℝ) (n : ℕ) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex ell.1,
    if piece.1 ≤ n then associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon else 1

private theorem epsilonPrefix_zero : epsilonPrefix (d := d) choice epsilon 0 = 1 := by
  apply Finset.prod_eq_one
  intro piece _
  have positivePiece := (Finset.mem_Icc.mp piece.2).1
  exact ite_eq_right (by omega)

private theorem epsilonPrefix_step (n : ℕ) (bounded : n + 1 ≤ ell.1) :
    epsilonPrefix (d := d) choice epsilon (n + 1) =
      associatedIntegralEpsilonFactor d ((source choice).pieces (pieceIndex n bounded)).1.data epsilon *
        epsilonPrefix (d := d) choice epsilon n := by
  have each (piece : PositiveCumulantLayerIndex ell.1) :
      (if piece.1 ≤ n + 1 then associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon else 1) =
      (if piece = pieceIndex n bounded then
        associatedIntegralEpsilonFactor d ((source choice).pieces (pieceIndex n bounded)).1.data epsilon else 1) *
      (if piece.1 ≤ n then associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon else 1) := by
    by_cases same : piece = pieceIndex n bounded
    · subst piece
      simp only [pieceIndex, le_refl, Nat.not_succ_le_self, ↓reduceIte, mul_one]
    · have different : piece.1 ≠ n + 1 := fun eq => same (Subtype.ext eq)
      rw [ite_eq_right same, one_mul]
      have conditions : piece.1 ≤ n + 1 ↔ piece.1 ≤ n := by omega
      by_cases active : piece.1 ≤ n + 1
      · rw [ite_eq_left active, ite_eq_left (conditions.mp active)]
      · rw [ite_eq_right active, ite_eq_right (fun before => active (conditions.mpr before))]
  unfold epsilonPrefix
  rw [Finset.prod_congr rfl (fun piece _ => each piece), Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

private def forestBoundary :
    ((source choice).pieces (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention :=
  fun link => boundary ((forest (normalizedSections parameters) choice).linkEdgeEquiv.symm
    (((forest (normalizedSections parameters) choice).linkForest.linkEquivOfRealizes
      ((source choice).pieces (equation588FirstPositiveLayer ell)).1
      (forest_realizes (normalizedSections parameters) choice)).symm link))

/-- Every original corrected-forest edge has its same actual whole link
and boundary convention. Isolated vertices introduce no additional links. -/
def initialGainSourceBoundary : (whole choice).incidence.Link → InitialLinkBoundaryConvention :=
  fun link => forestBoundary choice boundary
    (Section15StructuralEngine.equation588CandidateRawLinkEquivFirstPieceLink (structural choice) link)

private def literalInput (z : Configuration d (whole choice).incidence.lineCount) : ℝ :=
  initialGainForestInput (forest (normalizedSections parameters) choice) epsilon fA boundary
      (rootRead choice 0 (Nat.zero_le _) z) * futureFactor choice tau fA 0 z

private def operatorPrefix : (n : ℕ) → (bounded : n ≤ ell.1) →
    Configuration d (whole choice).incidence.lineCount → ℝ
  | 0, _ => literalInput choice (epsilon := epsilon) tau fA boundary
  | n + 1, bounded => pieceUnsignedOperator (structural choice) (pieceIndex n bounded)
      (section5FullSourcePieceDeletion (structural choice) full (pieceIndex n bounded))
      Identity.equivFin Identity.equivFin hd positive tau (operatorPrefix n ((Nat.le_succ n).trans bounded))

private theorem linkFactor_read
    (z : Configuration d (whole choice).incidence.lineCount) :
    initialLinkFactor (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed (structural choice))
        Identity.equivFin (initialGainSourceBoundary choice boundary) epsilon z =
      ∏ edge : (forest (normalizedSections parameters) choice).Edge,
        initialLinkDistanceFactor (boundary edge) d epsilon
          (Section5Equation588.literalInitialForestDistance (rootRead choice 0 (Nat.zero_le _) z) edge.1) := by
  let F := forest (normalizedSections parameters) choice
  let first := equation588FirstPositiveLayer ell
  let M := ((source choice).pieces first).1
  let realizes : F.linkForest.Realizes M := forest_realizes (normalizedSections parameters) choice
  let lowest := (Section15StructuralEngine.equation588Piece_singleLayerAt (structural choice) first).1
  let embed : Equation571InitialVertex F.linkSupport → Equation571InitialVertex ((source choice).roots (equation588ZeroRootIndex ell)) :=
    fun label => ⟨label.1, (Finset.mem_sdiff.mp label.2).1⟩
  let phases : Equation571InitialVertex F.linkSupport → PhasePoint d := fun label =>
    z (raw choice first (F.linkForest.vertexEmbeddingOfRealizes M realizes lowest label).1).val
  have vertex (label : Equation571InitialVertex F.linkSupport) :
      phases label = rootRead choice 0 (Nat.zero_le _) z (embed label) := by
    have lines : (F.linkForest.vertexEmbeddingOfRealizes M realizes lowest label).1 =
        definition514MarkedLineOfPreviousLabel (marked choice first) (embed label) := by
      apply M.labels.injective
      exact (F.linkForest.vertexEmbeddingOfRealizes_label M realizes lowest label).trans
        (definition514MarkedLineOfPreviousLabel_label (marked choice first) (embed label)).symm
    change z (raw choice first _).val = z (raw choice first _).val
    rw [lines]
    exact congrArg (fun line : M.data.incidence.Line => z (raw choice first line).val)
      (Identity.equivFin.injective rfl)
  have pairRead (edge : F.Edge) : Sym2.map embed (F.linkEdgeEquiv edge).1 = edge.1 := by
    apply Sym2.map.injective Subtype.val_injective
    rw [Sym2.map_map]
    exact F.linkEdgeEquiv_labelPair edge
  have distanceRead (edge : F.Edge) :
      Section5Equation588.literalInitialForestDistance phases (F.linkEdgeEquiv edge).1 =
        Section5Equation588.literalInitialForestDistance (rootRead choice 0 (Nat.zero_le _) z) edge.1 := by
    rw [← pairRead edge]
    have phaseRead : phases = fun label => rootRead choice 0 (Nat.zero_le _) z (embed label) := funext vertex
    rw [phaseRead]
    obtain ⟨⟨left, right⟩, read⟩ := Sym2.mk_surjective (F.linkEdgeEquiv edge).1
    rw [← read]
    rfl
  refine (structuralSplice_initialLinkFactor_eq_firstPieceFactor (structural choice)
    Identity.equivFin Identity.equivFin (forestBoundary choice boundary) epsilon z).trans ?_
  refine (Section5Equation588.initialLinkFactor_eq_literalInitialForestProduct
    F.linkForest M realizes lowest Identity.equivFin (forestBoundary choice boundary) epsilon
    (fun label => z (Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw
      (structural choice) (Identity.equivFin.symm label)).val)).trans ?_
  change (∏ edge : F.linkForest.Edge,
    initialLinkDistanceFactor (forestBoundary choice boundary (F.linkForest.linkEquivOfRealizes M realizes edge))
      d epsilon (Section5Equation588.literalInitialForestDistance phases edge.1)) = _
  rw [← F.linkEdgeEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  have boundaryRead : forestBoundary choice boundary
      (F.linkForest.linkEquivOfRealizes M realizes (F.linkEdgeEquiv edge)) = boundary edge := by
    change boundary (F.linkEdgeEquiv.symm
      ((F.linkForest.linkEquivOfRealizes M realizes).symm
        (F.linkForest.linkEquivOfRealizes M realizes (F.linkEdgeEquiv edge)))) = boundary edge
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [boundaryRead, distanceRead]

private theorem literalInput_eq
    (z : Configuration d (whole choice).incidence.lineCount) :
    literalInput choice (epsilon := epsilon) tau fA boundary z =
      (decoratedCandidate (normalizedSections parameters) choice).gain.factor d epsilon *
        sourcePieceUnsignedBirthInput (structural choice) Identity.equivFin tau epsilon fA
          (initialGainSourceBoundary choice boundary) z := by
  let F := forest (normalizedSections parameters) choice
  let first := equation588FirstPositiveLayer ell
  have future : futureFactor choice tau fA 0 z =
      ∏ piece : PositiveCumulantLayerIndex ell.1, birthFactor choice tau fA piece z := by
    apply Finset.prod_congr rfl
    intro piece _
    exact ite_eq_left (by have lower := (Finset.mem_Icc.mp piece.2).1; omega)
  have initialRead :
      (∏ label : Equation571InitialVertex ((source choice).roots (equation588ZeroRootIndex ell)),
        |fA 0 (rootRead choice 0 (Nat.zero_le _) z label)|) =
      ∏ label : Equation571InitialVertex ((source choice).roots (equation588ZeroRootIndex ell)),
        |fA 0 (z (raw choice first
          ((((source choice).pieces first).1.labels.linesLabeledByEquiv
            ((source choice).roots (equation588ZeroRootIndex ell))
            (by
              rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
              exact (source choice).previousRoot_subset_labelSet first)).symm label).1).val)| := by
    apply Finset.prod_congr rfl
    intro label _
    rfl
  have sourceRead : sourcePieceUnsignedBirthInput (structural choice) Identity.equivFin tau epsilon fA
        (initialGainSourceBoundary choice boundary) z =
      initialLinkFactor (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed (structural choice))
        Identity.equivFin (initialGainSourceBoundary choice boundary) epsilon z *
          ((∏ piece : PositiveCumulantLayerIndex ell.1, birthFactor choice tau fA piece z) *
            ∏ label : Equation571InitialVertex ((source choice).roots (equation588ZeroRootIndex ell)),
              |fA 0 (rootRead choice 0 (Nat.zero_le _) z label)|) := by
    unfold sourcePieceUnsignedBirthInput
    exact congrArg (fun initial : ℝ =>
      initialLinkFactor (Section15StructuralEngine.equation588CandidateMoleculeData_wellFormed (structural choice))
        Identity.equivFin (initialGainSourceBoundary choice boundary) epsilon z *
          ((∏ piece : PositiveCumulantLayerIndex ell.1, birthFactor choice tau fA piece z) * initial))
      initialRead.symm
  rw [decoratedCandidate_gain_factor, sourceRead]
  unfold literalInput initialGainForestInput initialGainForestWeight
  rw [future, linkFactor_read]
  let initialTensor : ℝ :=
    ∏ label : Equation571InitialVertex ((source choice).roots (equation588ZeroRootIndex ell)),
      |fA 0 (rootRead choice 0 (Nat.zero_le _) z label)|
  let gain : ℝ := initialLinkFarFactor d epsilon ^ F.gainSet.card
  let links : ℝ := ∏ edge : F.Edge,
    initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance (rootRead choice 0 (Nat.zero_le _) z) edge.1)
  let births : ℝ := ∏ piece : PositiveCumulantLayerIndex ell.1, birthFactor choice tau fA piece z
  change (initialTensor * (gain * links)) * births = gain * (links * (births * initialTensor))
  ring

private theorem birthFactor_insert (n : ℕ) (bounded : n + 1 ≤ ell.1)
    (localInput : Configuration d ((source choice).pieces (pieceIndex n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole choice).incidence.lineCount) :
    birthFactor choice tau fA (pieceIndex n bounded) (insert choice (pieceIndex n bounded) localInput z) =
      ∏ line : (marked choice (pieceIndex n bounded)).molecule.1.data.incidence.Line,
        if (marked choice (pieceIndex n bounded)).molecule.1.labels line ∈
          (marked choice (pieceIndex n bounded)).previousLabels then 1
        else |fA ((n : ℝ≥0) * tau.1) (localInput line.val)| := by
  unfold birthFactor
  simp only [insert_on]
  symm
  let selected := fun line : (marked choice (pieceIndex n bounded)).molecule.1.data.incidence.Line =>
    (marked choice (pieceIndex n bounded)).molecule.1.labels line ∈
      (marked choice (pieceIndex n bounded)).previousLabels
  let value := fun line : (marked choice (pieceIndex n bounded)).molecule.1.data.incidence.Line =>
    if selected line then (1 : ℝ) else |fA ((n : ℝ≥0) * tau.1) (localInput line.val)|
  change (∏ line, value line) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype selected value]
  have selectedOne : (∏ line : {line // selected line}, value line.1) = 1 :=
    Finset.prod_eq_one (fun line _ => ite_eq_left line.2)
  rw [selectedOne, one_mul]
  exact Finset.prod_congr rfl (fun line _ => ite_eq_right line.2)

private theorem native_scale (piece : PositiveCumulantLayerIndex ell.1) (left right : ℝ)
    (density : Configuration d ((source choice).pieces piece).1.data.incidence.lineCount → ℝ)
    (output : Configuration d ((source choice).pieces piece).1.data.incidence.lineCount) :
    geometricUnsignedOperator (section5FullSourcePieceDeletion (structural choice) full piece)
      Identity.equivFin hd positive tau (fun initial => left * density initial * right) output =
    left * geometricUnsignedOperator (section5FullSourcePieceDeletion (structural choice) full piece)
      Identity.equivFin hd positive tau density output * right := by
  let deleted : AllODeletedCMolecule ((source choice).pieces piece).1.data :=
    section5FullSourcePieceDeletion (structural choice) full piece
  change geometricUnsignedOperator deleted Identity.equivFin hd positive tau
      (fun initial => left * density initial * right) output =
    left * geometricUnsignedOperator deleted Identity.equivFin hd positive tau density output * right
  unfold geometricUnsignedOperator
  rw [← tsum_mul_left, ← tsum_mul_right]
  apply tsum_congr
  intro initial
  by_cases member : initial.1 ∈ geometricReductionSupport deleted Identity.equivFin hd positive tau
  · simp only [Set.indicator_of_mem member]
  · simp only [Set.indicator_of_notMem member, mul_zero, zero_mul]

private theorem prefix_read (n : ℕ) (bounded : n ≤ ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    epsilonPrefix (d := d) choice epsilon n *
        operatorPrefix choice full hd positive tau fA boundary n bounded z =
      geometricHistoryKernel choice full positiveH hd positive tau fA boundary n bounded
        (rootRead choice n bounded z, historyRead choice full positiveH hd positive tau fA boundary n bounded z) *
      futureFactor choice tau fA n z := by
  induction n generalizing z with
  | zero =>
      rw [epsilonPrefix_zero, one_mul]
      rfl
  | succ n ih =>
      let next := pieceIndex n bounded
      let lower : n ≤ ell.1 := (Nat.le_succ n).trans bounded
      let previous := operatorPrefix choice full hd positive tau fA boundary n lower
      let ePrevious := epsilonPrefix (d := d) choice epsilon n
      let eCurrent := associatedIntegralEpsilonFactor d ((source choice).pieces next).1.data epsilon
      let remaining := futureFactor choice tau fA (n + 1) z
      let density : Configuration d ((source choice).pieces next).1.data.incidence.lineCount → ℝ :=
        definition514MarkedEquation542Input d (marked choice next)
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|)
        (fun previous => geometricHistoryKernel choice full positiveH hd positive tau fA boundary n lower
          (previous, historyRead choice full positiveH hd positive tau fA boundary n lower z))
      have densityRead (localInput : Configuration d ((source choice).pieces next).1.data.incidence.lineCount) :
          ePrevious * previous (insert choice next localInput z) = density localInput * remaining := by
        have read := ih lower (insert choice next localInput z)
        rw [historyRead_insert choice full positiveH hd positive tau fA boundary n lower next
          (Nat.lt_succ_self n), rootRead_insert choice n bounded] at read
        rw [futureFactor_step choice tau fA n bounded,
          futureFactor_insert choice tau fA n bounded, birthFactor_insert choice tau fA n bounded] at read
        change ePrevious * previous (insert choice next localInput z) = _ at read
        rw [read]
        dsimp only [density, definition514MarkedEquation542Input, remaining]
        ring
      let native : (Configuration d ((source choice).pieces next).1.data.incidence.lineCount → ℝ) →
          Configuration d ((source choice).pieces next).1.data.incidence.lineCount → ℝ :=
        geometricUnsignedOperator
          (section5FullSourcePieceDeletion (structural choice) full next) Identity.equivFin hd positive tau
      have scalePrevious : ePrevious * native (fun localInput => previous (insert choice next localInput z))
          (project choice next z) =
          native (fun localInput => ePrevious * previous (insert choice next localInput z)) (project choice next z) := by
        have scale := native_scale choice full hd positive tau next ePrevious 1
          (fun localInput => previous (insert choice next localInput z)) (project choice next z)
        change native (fun localInput => ePrevious * previous (insert choice next localInput z) * 1)
          (project choice next z) =
          ePrevious * native (fun localInput => previous (insert choice next localInput z)) (project choice next z) * 1 at scale
        simpa only [mul_one] using scale.symm
      have scaleRemaining : native (fun localInput => density localInput * remaining) (project choice next z) =
          native density (project choice next z) * remaining := by
        have scale := native_scale choice full hd positive tau next 1 remaining density (project choice next z)
        change native (fun localInput => 1 * density localInput * remaining) (project choice next z) =
          1 * native density (project choice next z) * remaining at scale
        simpa only [one_mul] using scale
      have nextRead : operatorPrefix choice full hd positive tau fA boundary (n + 1) bounded z =
          native (fun localInput => previous (insert choice next localInput z)) (project choice next z) :=
        pieceUnsignedOperator_readback (structural choice) next
          (section5FullSourcePieceDeletion (structural choice) full next) Identity.equivFin Identity.equivFin
          hd positive tau previous z
      rw [epsilonPrefix_step choice (epsilon := epsilon) n bounded, nextRead, mul_assoc, scalePrevious]
      simp_rw [densityRead]
      rw [scaleRemaining, ← mul_assoc]
      congr 1
      change eCurrent * native density (project choice next z) =
        eCurrent * native density (assembleMoleculeConfiguration Identity.equivFin
          (definition514RootConfigurationOfLabels d (marked choice next) (currentRead choice next z),
            nonrootRead choice next z))
      exact congrArg (fun phases : Configuration d ((source choice).pieces next).1.data.incidence.lineCount =>
        eCurrent * native density phases) (project_assemble choice next z).symm

private theorem operatorPrefix_eq_fold (n : ℕ) (bounded : n ≤ ell.1) :
    operatorPrefix choice full hd positive tau fA boundary n bounded =
      (List.ofFn (fun index : Fin n => pieceUnsignedOperator (structural choice)
        (pieceIndex index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded)))
        (section5FullSourcePieceDeletion (structural choice) full
          (pieceIndex index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded))))
        Identity.equivFin Identity.equivFin hd positive tau)).foldl
        (fun density operator => operator density) (literalInput choice (epsilon := epsilon) tau fA boundary) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      change pieceUnsignedOperator (structural choice) (pieceIndex n bounded)
        (section5FullSourcePieceDeletion (structural choice) full (pieceIndex n bounded))
        Identity.equivFin Identity.equivFin hd positive tau
        (operatorPrefix choice full hd positive tau fA boundary n ((Nat.le_succ n).trans bounded)) = _
      rw [ih]
      rfl

/-- Read the original terminal label coordinates and every original lower
nonroot history from the SAME full structural configuration. The history
carrier is that of the already constructed original PAPER history. -/
def fullSourceHistoryCoordinates
    (z : Configuration d (whole choice).incidence.lineCount) :
    LabelConfiguration d ((source choice).roots (equation587TerminalRootIndex ell)) ×
      History choice full positiveH hd positive tau fA boundary ell.1 le_rfl :=
  (rootRead choice ell.1 le_rfl z,
    historyRead choice full positiveH hd positive tau fA boundary ell.1 le_rfl z)

/-- Exact full-coordinate readback for the original normalized source.
Every original birth factor and epsilon factor is retained. This equality
is pointwise, before integrating any geometric history variable, and uses
the existing complete geometric operator product with the same link input
and exactly one actual decorated gain factor. -/
theorem fullSource_geometricHistory_eq_operatorProduct
    (z : Configuration d (whole choice).incidence.lineCount) :
    geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
        (fullSourceHistoryCoordinates choice full positiveH hd positive tau fA boundary z) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon) *
      Section5GeometricOperatorProduct.operatorProduct (structural choice)
        (section5FullSourcePieceDeletion (structural choice) full)
        Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
        (fun initial => (decoratedCandidate (normalizedSections parameters) choice).gain.factor d epsilon *
          sourcePieceUnsignedBirthInput (structural choice) Identity.equivFin tau epsilon fA
            (initialGainSourceBoundary choice boundary) initial) z := by
  have futureOne : futureFactor choice tau fA ell.1 z = 1 := by
    apply Finset.prod_eq_one
    intro piece _
    exact ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp piece.2).2)
  have epsilonRead : epsilonPrefix (d := d) choice epsilon ell.1 =
      ∏ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon := by
    apply Finset.prod_congr rfl
    intro piece _
    exact ite_eq_left (Finset.mem_Icc.mp piece.2).2
  have productRead : operatorPrefix choice full hd positive tau fA boundary ell.1 le_rfl =
      Section5GeometricOperatorProduct.operatorProduct (structural choice)
        (section5FullSourcePieceDeletion (structural choice) full)
        Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
        (literalInput choice (epsilon := epsilon) tau fA boundary) := by
    rw [operatorPrefix_eq_fold]
    rfl
  have result := prefix_read choice full positiveH hd positive tau fA boundary ell.1 le_rfl z
  rw [futureOne, mul_one, epsilonRead, productRead] at result
  have inputRead : literalInput choice (epsilon := epsilon) tau fA boundary =
      fun initial => (decoratedCandidate (normalizedSections parameters) choice).gain.factor d epsilon *
        sourcePieceUnsignedBirthInput (structural choice) Identity.equivFin tau epsilon fA
          (initialGainSourceBoundary choice boundary) initial :=
    funext (literalInput_eq choice tau fA boundary)
  rw [inputRead] at result
  exact result.symm

/-- The same actual coordinate reader at a prefix, for the original
history-volume induction. At the terminal index this is definitionally
`fullSourceHistoryCoordinates`; no second history carrier is introduced. -/
def fullSourcePrefixHistoryCoordinates (n : ℕ) (bounded : n ≤ ell.1)
    (z : Configuration d (whole choice).incidence.lineCount) :
    LabelConfiguration d ((source choice).roots (rootIndex n bounded)) ×
      History choice full positiveH hd positive tau fA boundary n bounded :=
  (rootRead choice n bounded z,
    historyRead choice full positiveH hd positive tau fA boundary n bounded z)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainGeometricHistoryProduct
