module

public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryPrefix
public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryCoordinates
public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryComparison
public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryInput

/-!
# The actual corrected exceptional history in the same structural product

The original exceptional top is applied to the corrected lower history.
Only the finite native-coordinate readback is required here; the initial
gain input, prefix volume chart, and complete native operator algebra are
the existing proved inputs. The source carrier remains the corrected one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryProduct
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainForestWeight
open Section5InitialGainErrorSource Section5InitialGainErrorHistoryRaw
open Section5InitialGainErrorHistoryPrefix Section5InitialGainErrorHistoryCoordinates
open Section5InitialGainErrorHistoryComparison Section5InitialGainErrorHistoryInput
open Section5InitialGainPaperHistoryGeometricReadback
open Section5InitialGainGeometricHistoryProduct Section5InitialGainFullSourceHistoryCoordinates
open Section15StructuralEngine Section5GeometricOperatorReadback Section5GeometricPieceOperators
open Section5SourcePieceUnsignedQIntegral Section5NativeGeometricPrefixStep
open Section5GeometricCSourceWeight Definition322323GeometricDynamicsIntegral
open Section5FullErrorSourceGeometricProduct (fullErrorSourcePieceIndexEquiv)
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
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩
private abbrev prior := sequence (ell := previousLayer two) (normalizedSections parameters) choice
private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule
private abbrev S := errorSourceSequence two retained previous included choice
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData
  (S two retained previous included choice)

variable (full : ∀ piece, ((prior two previous choice).pieces piece).1.data.IsFull)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (ell := previousLayer two) (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private def kernel := errorSourceGeometricHistoryKernel two retained previous included
  (previous_positive retained previous included) ⟨choice, full⟩ hd positive tau fA boundary

private theorem ofFn_prefix_last {α : Type*} {n : ℕ} (positiveN : 0 < n) (f : Fin n → α) :
    List.ofFn f =
      List.ofFn (fun index : Fin (n - 1) => f ⟨index.1, by omega⟩) ++ [f ⟨n - 1, by omega⟩] := by
  cases n with
  | zero => omega
  | succ n =>
      change List.ofFn f = List.ofFn (fun index : Fin n => f index.castSucc) ++ [f (Fin.last n)]
      simpa only [List.concat_eq_append] using List.ofFn_succ' f



private def topProject (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    Configuration d (terminal retained).data.incidence.lineCount :=
  fun particle => z ((topRaw two retained previous included choice ⟨particle⟩).val)

private def topInsert (localInput : Configuration d (terminal retained).data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    Configuration d (whole two retained previous included choice).incidence.lineCount :=
  insertConfiguration (topEmbedding two retained previous included choice) localInput z

private theorem topInsert_on (localInput : Configuration d (terminal retained).data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount)
    (line : (terminal retained).data.incidence.Line) :
    topInsert two retained previous included choice localInput z
      (topRaw two retained previous included choice line).val = localInput line.val := by
  change insertConfiguration (topEmbedding two retained previous included choice) localInput z
    (topEmbedding two retained previous included choice line.val) = localInput line.val
  rw [insertConfiguration, dite_eq_left ⟨line.val, rfl⟩]
  exact congrArg localInput ((Equiv.ofInjective (topEmbedding two retained previous included choice)
    (topEmbedding two retained previous included choice).injective).symm_apply_apply line.val)


private theorem historyRead_topInsert (n : ℕ) (bounded : n ≤ ell.1 - 1)
    (localInput : Configuration d (terminal retained).data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    historyRead two retained previous included choice full hd positive tau fA boundary n bounded
        (topInsert two retained previous included choice localInput z) =
      historyRead two retained previous included choice full hd positive tau fA boundary n bounded z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Prod.ext
      · funext line
        exact dite_eq_right (top_nonroot_absent two retained previous included choice (pieceIndex (ell := ell) n bounded) line)
      · exact ih ((Nat.le_succ n).trans bounded)

private def topPreviousRead (localInput : Configuration d (terminal retained).data.incidence.lineCount) :
    LabelConfiguration d previous :=
  fun label => localInput ((((terminal retained).labels.linesLabeledByEquiv previous included).symm label).1.val)


private theorem rootRead_positive (n : ℕ) (bounded : n ≤ ell.1 - 1) (positiveN : 0 < n) :
    rootRead (d := d) two retained previous included choice n bounded =
      currentRead two retained previous included choice ⟨n, Finset.mem_Icc.mpr ⟨positiveN, bounded⟩⟩ := by
  cases n with
  | zero => omega
  | succ n => rfl

private theorem rootRead_topInsert
    (localInput : Configuration d (terminal retained).data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    rootRead two retained previous included choice (ell.1 - 1) le_rfl
        (topInsert two retained previous included choice localInput z) =
      Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (prior two previous choice)
        (topPreviousRead retained previous included localInput) := by
  funext label
  have reader : rootRead (d := d) two retained previous included choice (ell.1 - 1) le_rfl =
      currentRead two retained previous included choice
        (equation587TerminalPositiveLayer (previousLayer two)) :=
    rootRead_positive two retained previous included choice (ell.1 - 1) le_rfl (by omega)
  rw [reader]
  change topInsert two retained previous included choice localInput z
      (lowerRaw two retained previous included choice
        (equation587TerminalPositiveLayer (previousLayer two))
        ((rootNames two previous choice (equation587TerminalPositiveLayer (previousLayer two))).symm label).1).val = _
  have moved := congrArg
    (fun line : (whole two retained previous included choice).incidence.Line =>
      topInsert two retained previous included choice localInput z line.val)
    (top_previous_raw two retained previous included choice
      ((rootNames two previous choice (equation587TerminalPositiveLayer (previousLayer two))).symm label))
  refine moved.trans ((topInsert_on two retained previous included choice localInput z _).trans ?_)
  congr 2
  apply congrArg (fun name : {label : ℕ // label ∈ previous} =>
    (((terminal retained).labels.linesLabeledByEquiv previous included).symm name).1)
  apply Subtype.ext
  have nameRead : ((prior two previous choice).pieces
      (equation587TerminalPositiveLayer (previousLayer two))).1.labels
        ((rootNames two previous choice
          (equation587TerminalPositiveLayer (previousLayer two))).symm label).1 = label.1 :=
    congrArg Subtype.val ((rootNames two previous choice
      (equation587TerminalPositiveLayer (previousLayer two))).apply_symm_apply label)
  exact nameRead


private theorem topBirth_insert
    (localInput : Configuration d (terminal retained).data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    topBirth two retained previous included choice tau fA
        (topInsert two retained previous included choice localInput z) =
      ∏ line : (terminal retained).data.incidence.Line,
        if (terminal retained).labels line ∈ previous then 1
        else |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) (localInput line.val)| := by
  unfold topBirth
  simp only [topInsert_on]
  symm
  let selected := fun line : (terminal retained).data.incidence.Line => (terminal retained).labels line ∈ previous
  let value := fun line : (terminal retained).data.incidence.Line =>
    if selected line then (1 : ℝ) else |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) (localInput line.val)|
  change (∏ line, value line) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype selected value]
  have one : (∏ line : {line // selected line}, value line.1) = 1 :=
    Finset.prod_eq_one (fun line _ => ite_eq_left line.2)
  rw [one, one_mul]
  exact Finset.prod_congr rfl (fun line _ => ite_eq_right line.2)



private def transportedEmbedding (piece : PositiveCumulantLayerIndex ell.1)
    {M : LabeledMolecule}
    (same : ((errorSourceSequence two retained previous included choice).pieces piece).1 = M) :
    Fin M.data.incidence.lineCount ↪ Fin (whole two retained previous included choice).incidence.lineCount :=
  ⟨fun particle => (Section15StructuralEngine.equation588PieceLineToCandidateRaw
    (errorSourceSequence two retained previous included choice) piece
    ((equalIso same.symm).incidenceIso.lineEquiv ⟨particle⟩)).val, by
      intro first second equal
      have equalLine := Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective
        (errorSourceSequence two retained previous included choice) piece
        (Identity.equivFin.injective equal)
      exact congrArg (fun line => line.val) ((equalIso same.symm).incidenceIso.lineEquiv.injective equalLine)⟩

private theorem piece_read (piece : PositiveCumulantLayerIndex ell.1)
    {M : LabeledMolecule}
    (same : ((errorSourceSequence two retained previous included choice).pieces piece).1 = M)
    (Mfull : M.data.IsFull)
    (density : Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    pieceUnsignedOperator (errorSourceSequence two retained previous included choice) piece
      (section5FullSourcePieceDeletion (errorSourceSequence two retained previous included choice)
        (errorSourceSequence_isFull two retained previous included choice full) piece)
      Identity.equivFin Identity.equivFin hd positive tau density z =
      geometricUnsignedOperator
        (Classical.choice (allODeletedCMolecule_nonempty_of_isFull M.data M.wellFormed Mfull))
        Identity.equivFin hd positive tau
        (fun localInput => density (insertConfiguration
          (transportedEmbedding two retained previous included choice piece same) localInput z))
        (fun particle => z (transportedEmbedding two retained previous included choice piece same particle)) := by
  subst M
  exact pieceUnsignedOperator_readback
    (errorSourceSequence two retained previous included choice) piece
    (section5FullSourcePieceDeletion (errorSourceSequence two retained previous included choice)
      (errorSourceSequence_isFull two retained previous included choice full) piece)
    Identity.equivFin Identity.equivFin hd positive tau density z


private theorem operatorPrefix_fold (n : ℕ) (bounded : n ≤ ell.1 - 1) :
    operatorPrefix two retained previous included choice full hd positive tau fA boundary n bounded =
      (List.ofFn (fun index : Fin n => pieceUnsignedOperator
        (errorSourceSequence two retained previous included choice)
        (includePiece (pieceIndex (ell := ell) index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded))))
        (section5FullSourcePieceDeletion (errorSourceSequence two retained previous included choice)
          (errorSourceSequence_isFull two retained previous included choice full)
          (includePiece (pieceIndex (ell := ell) index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded)))))
        Identity.equivFin Identity.equivFin hd positive tau)).foldl
        (fun density operator => operator density)
        (literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      funext z
      have read := (piece_read two retained previous included choice full hd positive tau
        (includePiece (pieceIndex (ell := ell) n bounded))
        (lower_piece two retained previous included choice (pieceIndex (ell := ell) n bounded))
        (full (pieceIndex (ell := ell) n bounded))
        (operatorPrefix two retained previous included choice full hd positive tau fA boundary
          n ((Nat.le_succ n).trans bounded)) z).symm
      exact read.trans (congrArg
        (fun density : Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ =>
          pieceUnsignedOperator (errorSourceSequence two retained previous included choice)
            (includePiece (pieceIndex (ell := ell) n bounded))
            (section5FullSourcePieceDeletion (errorSourceSequence two retained previous included choice)
              (errorSourceSequence_isFull two retained previous included choice full)
              (includePiece (pieceIndex (ell := ell) n bounded)))
            Identity.equivFin Identity.equivFin hd positive tau density z)
        (ih ((Nat.le_succ n).trans bounded)))


private theorem top_assemble
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    assembleMoleculeConfiguration Identity.equivFin
      ((errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1,
        (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.1) =
      topProject two retained previous included choice z := by
  funext particle
  let line : (terminal retained).data.incidence.Line := ⟨particle⟩
  by_cases root : (terminal retained).data.layers.IsRootLine line
  · exact assembleMoleculeConfiguration_root_apply Identity.equivFin _ _ ⟨line, root⟩
  · exact assembleMoleculeConfiguration_nonroot_apply Identity.equivFin _ _ ⟨line, root⟩


private theorem historyRead_original
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount)
    (old : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData
      (Section15StructuralSequence.ofRegular (prior two previous choice))).incidence.lineCount)
    (same : ∀ piece (line : NonrootLine ((prior two previous choice).pieces piece).1.data.layers),
      old (Section15StructuralEngine.equation588PieceLineToCandidateRaw (Section15StructuralSequence.ofRegular (prior two previous choice))
        piece line.1).val = z (lowerRaw two retained previous included choice piece line.1).val)
    (n : ℕ) (bounded : n ≤ ell.1 - 1) :
    historyRead two retained previous included choice full hd positive tau fA boundary n bounded z =
      (fullSourcePrefixHistoryCoordinates (ell := previousLayer two) choice full
        (previous_positive retained previous included) hd positive tau fA boundary n bounded old).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Prod.ext
      · funext line
        exact (same (pieceIndex (ell := ell) n bounded) line).symm
      · exact ih ((Nat.le_succ n).trans bounded)


private theorem historyRead_coordinates
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    historyRead two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl z =
      (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.2 := by
  let P := Section15StructuralSequence.ofRegular (prior two previous choice)
  obtain ⟨coordinates, owners, _preserving, _epsilon, _shear⟩ :=
    Section5SpliceMeasure.structuralSplice_nonrootVolume_epsilon_and_finalShear P d epsilon positive
  let pieces := fun piece (line : NonrootLine ((prior two previous choice).pieces piece).1.data.layers) =>
    z (lowerRaw two retained previous included choice piece line.1).val
  let old := assembleMoleculeConfiguration Identity.equivFin
    ((fun _ => (0 : PhasePoint d)), coordinates pieces)
  have same (piece : PositiveCumulantLayerIndex (ell.1 - 1))
      (line : NonrootLine ((prior two previous choice).pieces piece).1.data.layers) :
      old (Section15StructuralEngine.equation588PieceLineToCandidateRaw P piece line.1).val = pieces piece line := by
    obtain ⟨target, named, value⟩ := owners pieces piece line
    rw [← named]
    exact (assembleMoleculeConfiguration_nonroot_apply Identity.equivFin _ _ target).trans value
  have original := historyRead_original two retained previous included choice full hd positive tau fA boundary
    z old same (ell.1 - 1) le_rfl
  change historyRead two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl z =
    (fullSourceHistoryCoordinates (ell := previousLayer two) choice full
      (previous_positive retained previous included) hd positive tau fA boundary old).2 at original
  rw [original, fullSourcePiecesToHistory_read]
  change fullSourcePiecesToHistory (ell := previousLayer two) choice full
      (previous_positive retained previous included) hd positive tau fA boundary _ =
    fullSourcePiecesToHistory (ell := previousLayer two) choice full
      (previous_positive retained previous included) hd positive tau fA boundary _
  congr 1
  funext piece line
  exact same piece line


private theorem product_eq_topPrefix :
    Section5GeometricOperatorProduct.operatorProduct
        (errorSourceSequence two retained previous included choice)
        (section5FullSourcePieceDeletion (errorSourceSequence two retained previous included choice)
          (errorSourceSequence_isFull two retained previous included choice full))
        Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
        (literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary) =
      pieceUnsignedOperator (errorSourceSequence two retained previous included choice)
        (equation587TerminalPositiveLayer ell)
        (section5FullSourcePieceDeletion (errorSourceSequence two retained previous included choice)
          (errorSourceSequence_isFull two retained previous included choice full)
          (equation587TerminalPositiveLayer ell))
        Identity.equivFin Identity.equivFin hd positive tau
        (operatorPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl) := by
  let S := errorSourceSequence two retained previous included choice
  let op := fun piece : PositiveCumulantLayerIndex ell.1 =>
    pieceUnsignedOperator S piece
      (section5FullSourcePieceDeletion S
        (errorSourceSequence_isFull two retained previous included choice full) piece)
      Identity.equivFin Identity.equivFin hd positive tau
  let entry : Fin ell.1 → PositiveCumulantLayerIndex ell.1 := fun index =>
    ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  change (List.ofFn (fun index : Fin ell.1 => op (entry index))).foldl
      (fun density operator => operator density)
      (literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary) =
    op (equation587TerminalPositiveLayer ell)
      (operatorPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl)
  have split := ofFn_prefix_last (parameters := parameters) (ell := ell) (d := d) (n := ell.1) (by omega) (fun index : Fin ell.1 => op (entry index))
  rw [split, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have lastIndex : entry ⟨ell.1 - 1, by omega⟩ = equation587TerminalPositiveLayer ell := by
    apply Subtype.ext
    change ell.1 - 1 + 1 = ell.1
    omega
  have prefixLaw := operatorPrefix_fold (parameters := parameters) (ell := ell) (N := N) (s := s)
    two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl
  rw [lastIndex, prefixLaw]
  rfl

private theorem epsilon_product :
    (∏ piece : PositiveCumulantLayerIndex ell.1,
      associatedIntegralEpsilonFactor d
        ((errorSourceSequence two retained previous included choice).pieces piece).1.data epsilon) =
      associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
        epsilonPrefix (d := d) two previous choice epsilon (ell.1 - 1) := by
  rw [← (fullErrorSourcePieceIndexEquiv (ell := ell)).prod_comp]
  rw [Fintype.prod_option]
  change associatedIntegralEpsilonFactor d
      ((errorSourceSequence two retained previous included choice).pieces
        (equation587TerminalPositiveLayer ell)).1.data epsilon * _ = _
  rw [top_piece]
  congr 1
  apply Finset.prod_congr rfl
  intro piece _
  rw [ite_eq_left (Finset.mem_Icc.mp piece.2).2]
  exact congrArg (fun M : LabeledMolecule => associatedIntegralEpsilonFactor d M.data epsilon)
    (lower_piece two retained previous included choice piece)


private def allBirth (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex ell.1,
    ∏ line : {line : ((errorSourceSequence two retained previous included choice).pieces piece).1.data.incidence.Line //
      ((errorSourceSequence two retained previous included choice).pieces piece).1.labels line ∉
        (errorSourceSequence two retained previous included choice).roots (equation587PreviousRootIndex piece)},
      |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw (errorSourceSequence two retained previous included choice)
          piece line.1).val)|

private theorem birth_eq_of_eq (piece : PositiveCumulantLayerIndex ell.1) {M : LabeledMolecule}
    (same : ((errorSourceSequence two retained previous included choice).pieces piece).1 = M)
    {Q : Finset ℕ}
    (previousSame : (errorSourceSequence two retained previous included choice).roots
      (equation587PreviousRootIndex piece) = Q)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    (∏ line : {line : ((errorSourceSequence two retained previous included choice).pieces piece).1.data.incidence.Line //
      ((errorSourceSequence two retained previous included choice).pieces piece).1.labels line ∉
        (errorSourceSequence two retained previous included choice).roots (equation587PreviousRootIndex piece)},
      |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw (errorSourceSequence two retained previous included choice)
          piece line.1).val)|) =
    ∏ line : {line : M.data.incidence.Line // M.labels line ∉ Q},
      |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (z (transportedEmbedding two retained previous included choice piece same line.1.val))| := by
  subst M
  subst Q
  rfl

private theorem allBirth_original
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    allBirth two retained previous included choice tau fA z =
      futureFactor two retained previous included choice tau fA 0 z *
        topBirth two retained previous included choice tau fA z := by
  unfold allBirth
  rw [← (fullErrorSourcePieceIndexEquiv (ell := ell)).prod_comp, Fintype.prod_option]
  have top := birth_eq_of_eq two retained previous included choice tau fA
    (equation587TerminalPositiveLayer ell) (top_piece two retained previous included choice)
    (top_previous two retained previous included choice) z
  change _ = topBirth two retained previous included choice tau fA z at top
  have lower :
      (∏ piece : PositiveCumulantLayerIndex (ell.1 - 1),
        ∏ line : {line : ((errorSourceSequence two retained previous included choice).pieces
            (includePiece piece)).1.data.incidence.Line //
          ((errorSourceSequence two retained previous included choice).pieces (includePiece piece)).1.labels line ∉
            (errorSourceSequence two retained previous included choice).roots (equation587PreviousRootIndex (includePiece piece))},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw (errorSourceSequence two retained previous included choice)
              (includePiece piece) line.1).val)|) =
        futureFactor two retained previous included choice tau fA 0 z := by
    apply Finset.prod_congr rfl
    intro piece _
    rw [ite_eq_left (by have low := (Finset.mem_Icc.mp piece.2).1; omega)]
    exact birth_eq_of_eq two retained previous included choice tau fA (includePiece piece)
      (lower_piece two retained previous included choice piece)
      (lower_root two retained previous included choice (equation587PreviousRootIndex piece)) z
  exact (congrArg₂ (fun left right : ℝ => left * right) top lower).trans (mul_comm _ _)


private theorem rootRead_zero_eq_initialConfiguration
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {N s d : ℕ}
    (two : 2 ≤ ell.1)
    (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
      (parameters := parameters.definition57ParametersAt ell))
    (previous : Finset ℕ)
    (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)
    (z : Configuration d (Section15StructuralEngine.equation588CandidateMoleculeData
      (errorSourceSequence two retained previous included choice)).incidence.lineCount) :
    rootRead two retained previous included choice 0 (Nat.zero_le _) z =
      errorSourceInitialConfiguration two retained previous included choice z := by
  funext label
  let S := errorSourceSequence two retained previous included choice
  let first := equation588FirstPositiveLayer (previousLayer two)
  let marked := lowerMarked two previous choice first
  let original := definition514MarkedLineOfPreviousLabel marked label
  have zeroRoots : S.roots (equation588ZeroRootIndex ell) =
      (sequence (ell := previousLayer two) (normalizedSections parameters) choice).roots
        (equation588ZeroRootIndex (previousLayer two)) :=
    errorSourceSequence_roots two retained previous included choice
      (equation588ZeroRootIndex ell) (Nat.zero_le _)
  let named : Equation571InitialVertex (S.roots (equation588ZeroRootIndex ell)) :=
    ⟨label.1, by rw [zeroRoots]; exact label.2⟩
  have contained : S.roots (equation588ZeroRootIndex ell) ⊆
      (S.pieces (equation588FirstPositiveLayer ell)).1.labels.labelSet := by
    rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
    exact S.previousRoot_subset_labelSet _
  let selected :=
    (((S.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
      (S.roots (equation588ZeroRootIndex ell)) contained).symm named).1
  have lineRead : (lowerIso two retained previous included choice first).incidenceIso.lineEquiv original =
      selected := by
    apply (S.pieces (equation588FirstPositiveLayer ell)).1.labels.injective
    exact (lowerIso_labels two retained previous included choice first original).trans
      ((definition514MarkedLineOfPreviousLabel_label marked label).trans
        ((S.pieces (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv_symm_label
          (S.roots (equation588ZeroRootIndex ell)) contained named).symm)
  change z (Section15StructuralEngine.equation588PieceLineToCandidateRaw S
      (equation588FirstPositiveLayer ell)
      ((lowerIso two retained previous included choice first).incidenceIso.lineEquiv original)).val =
    z (Section15StructuralEngine.equation588PieceLineToCandidateRaw S
      (equation588FirstPositiveLayer ell) selected).val
  rw [lineRead]

private theorem literalInput_eq
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary z =
      (decoratedErrorSource two retained previous included choice).gain.factor d epsilon *
        sourcePieceUnsignedBirthInput (S two retained previous included choice) Identity.equivFin tau epsilon fA
          (errorSourceInitialBoundary two retained previous included choice boundary) z := by
  have inputRead := errorSourceInitialInput_eq two retained previous included choice boundary
    (epsilon := epsilon) tau fA z
  change initialGainForestInput (forest (ell := previousLayer two) (normalizedSections parameters) choice)
      epsilon fA boundary (errorSourceInitialConfiguration two retained previous included choice z) *
      allBirth two retained previous included choice tau fA z = _ at inputRead
  rw [← rootRead_zero_eq_initialConfiguration, allBirth_original] at inputRead
  exact inputRead

private theorem kernel_eq_topPrefix
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    kernel two retained previous included choice full hd positive tau fA boundary
        (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
        (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
      associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
        epsilonPrefix (d := d) two previous choice epsilon (ell.1 - 1) *
        pieceUnsignedOperator (S two retained previous included choice)
          (equation587TerminalPositiveLayer ell)
          (section5FullSourcePieceDeletion (S two retained previous included choice)
            (errorSourceSequence_isFull two retained previous included choice full)
            (equation587TerminalPositiveLayer ell))
          Identity.equivFin Identity.equivFin hd positive tau
          (operatorPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl) z := by
  let priorOp := operatorPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl
  let scale := epsilonPrefix (d := d) two previous choice epsilon (ell.1 - 1)
  let priorKernel := fun initial : Configuration d (terminal retained).data.incidence.lineCount =>
    geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included)
      hd positive tau fA boundary (ell.1 - 1) le_rfl
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (prior two previous choice)
        (topPreviousRead retained previous included initial),
        historyRead two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl z)
  let density := sourceInput (terminal retained) previous included
    (fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|)
    (fun root => geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included)
      hd positive tau fA boundary (ell.1 - 1) le_rfl
      (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (prior two previous choice) root,
        historyRead two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl z))
  have inputRead (initial : Configuration d (terminal retained).data.incidence.lineCount) :
      scale * priorOp (topInsert two retained previous included choice initial z) = density initial := by
    have prefixRead := prefix_read two retained previous included choice full hd positive tau fA boundary
      (ell.1 - 1) le_rfl (topInsert two retained previous included choice initial z)
    have remaining : futureFactor two retained previous included choice tau fA (ell.1 - 1)
        (topInsert two retained previous included choice initial z) = 1 :=
      Finset.prod_eq_one (fun piece _ => ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp piece.2).2))
    unfold remainingFactor at prefixRead
    rw [remaining, one_mul, historyRead_topInsert, rootRead_topInsert, topBirth_insert] at prefixRead
    change scale * priorOp (topInsert two retained previous included choice initial z) = _ at prefixRead
    rw [prefixRead]
    change priorKernel initial * _ = _ * priorKernel initial
    exact mul_comm _ _
  have topRead := piece_read two retained previous included choice full hd positive tau
    (equation587TerminalPositiveLayer ell) (top_piece two retained previous included choice)
    (fullErrorRetainedRepresentative_conditions retained).2 priorOp z
  change pieceUnsignedOperator _ _ _ _ _ _ _ _ priorOp z =
    geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
      (fun initial => priorOp (topInsert two retained previous included choice initial z))
      (topProject two retained previous included choice z) at topRead
  have step := geometricUnsignedOperator_insert_step (fullErrorRetainedDeletion retained)
    Identity.equivFin hd positive tau (topEmbedding two retained previous included choice) z
    priorOp density scale 1 1
    (fun initial => (inputRead initial).trans (mul_one (density initial)).symm)
  have scaled : scale * geometricUnsignedOperator (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau
      (fun initial => priorOp (topInsert two retained previous included choice initial z))
      (topProject two retained previous included choice z) =
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        density (topProject two retained previous included choice z) := by
    change scale * geometricUnsignedOperator (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau
      (fun initial => priorOp (insertConfiguration
        (topEmbedding two retained previous included choice) initial z))
      (fun particle => z (topEmbedding two retained previous included choice particle)) =
        geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
          density (fun particle => z (topEmbedding two retained previous included choice particle))
    simpa only [one_mul, mul_one] using step
  have kernelRead :
      kernel two retained previous included choice full hd positive tau fA boundary
          (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
          (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
        associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
          geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
            density (topProject two retained previous included choice z) := by
    change associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (sourceInput (terminal retained) previous included
          (fun point => |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) point|)
          (fun root => geometricHistoryKernel (ell := previousLayer two) choice full
            (previous_positive retained previous included) hd positive tau fA boundary (ell.1 - 1) le_rfl
            (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (prior two previous choice) root,
              (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.2)))
        (assembleMoleculeConfiguration Identity.equivFin
          ((errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1,
            (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.1)) = _
    rw [← historyRead_coordinates]
    exact congrArg (fun output => associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau density output)
      (top_assemble two retained previous included choice full hd positive tau fA boundary z)
  refine kernelRead.trans ((congrArg
    (fun value => associatedIntegralEpsilonFactor d (terminal retained).data epsilon * value) scaled.symm).trans ?_)
  rw [← topRead]
  exact (mul_assoc _ _ _).symm

/-- The original exceptional terminal and the entire corrected prefix
are the same actual structural product. All piece epsilon factors and the
single actual whole gain remain literal; no integral bound is a premise. -/
theorem errorSource_geometricHistory_eq_operatorProduct
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    errorSourceGeometricHistoryKernel two retained previous included
        (previous_positive retained previous included) ⟨choice, full⟩ hd positive tau fA boundary
        (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
        (errorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonFactor d ((S two retained previous included choice).pieces piece).1.data epsilon) *
        Section5GeometricOperatorProduct.operatorProduct (S two retained previous included choice)
          (section5FullSourcePieceDeletion (S two retained previous included choice)
            (errorSourceSequence_isFull two retained previous included choice full))
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (fun initial => (decoratedErrorSource two retained previous included choice).gain.factor d epsilon *
            sourcePieceUnsignedBirthInput (S two retained previous included choice) Identity.equivFin tau epsilon fA
              (errorSourceInitialBoundary two retained previous included choice boundary) initial) z := by
  have inputs := funext (literalInput_eq two retained previous included choice tau fA boundary (epsilon := epsilon))
  rw [← inputs, epsilon_product, product_eq_topPrefix]
  exact kernel_eq_topPrefix two retained previous included choice full hd positive tau fA boundary z

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryProduct
