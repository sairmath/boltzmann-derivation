module

public import Boltzmann.HardSphere.Section5FullErrorSourceJointGeometric
public import Boltzmann.HardSphere.Section5FullSourceGeometricHistoryIntegral
public import Boltzmann.HardSphere.Section5ExceptionalTerminalPrefixFaithfulness
public import Boltzmann.HardSphere.Section5StructuralSpliceInputDensity

/-!
# The original exceptional terminal and its regular history on the appended whole

The lower history retains its original native molecules and coordinates.
Only their actual embeddings into the appended structural source change.
The final step is the original exceptional terminal's geometric operator;
all epsilon factors precede the same finite ordered operator product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceGeometricProduct

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Section15StructuralEngine Section5ExceptionalTerminalPrefixFaithfulness
open Section5FullSourcePaperHistory Section5FullSourcePaperHistoryGeometricReadback
open Section5FullSourceGeometricHistoryProduct Section5FullErrorSourceJointGeometric
open Section5GeometricSourceStages Section5GeometricPieceOperators Section5GeometricOperatorReadback
open Section5GeometricOperatorProduct Section5SourcePieceForestIntegral Section5SpliceDensity
open Section5GeometricCSourceWeight Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators ENNReal

noncomputable section

private theorem ofFn_prefix_last {α : Type*} {n : ℕ} (positiveN : 0 < n) (f : Fin n → α) :
    List.ofFn f =
      List.ofFn (fun index : Fin (n - 1) => f ⟨index.1, by omega⟩) ++ [f ⟨n - 1, by omega⟩] := by
  cases n with
  | zero => omega
  | succ n =>
      change List.ofFn f = List.ofFn (fun index : Fin n => f index.castSucc) ++ [f (Fin.last n)]
      simpa only [List.concat_eq_append] using List.ofFn_succ' f


private def piecesWithTerminal {n : ℕ} (positiveN : 0 < n) :
    Option (PositiveCumulantLayerIndex (n - 1)) ≃ PositiveCumulantLayerIndex n where
  toFun
    | none => ⟨n, Finset.mem_Icc.mpr ⟨positiveN, le_rfl⟩⟩
    | some piece => ⟨piece.1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩
  invFun piece := if last : piece.1 = n then none else
    some ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, by
      have upper := (Finset.mem_Icc.mp piece.2).2
      omega⟩⟩
  left_inv piece := by
    cases piece with
    | none => simp only [↓reduceDIte]
    | some piece =>
        have notLast : piece.1 ≠ n := by have upper := (Finset.mem_Icc.mp piece.2).2; omega
        simp only [dite_eq_right notLast]
  right_inv piece := by
    dsimp only
    split_ifs with last
    · exact Subtype.ext last.symm
    · rfl

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (previous : Finset ℕ)
  (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private abbrev previousLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr
    ⟨by omega, (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private abbrev prior := sequence (ell := previousLayer two) (normalizedSections parameters) choice
private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule

private theorem terminal_member : Definition57ExactIsFErrorRepresentativeAtRoot
    (parameters.definition57ParametersAt ell) ell.1 (Finset.Icc 1 s) (terminal retained) :=
  (fullErrorRetainedRepresentative_conditions retained).1.1

/-- The original selected regular prefix followed by its SAME full error
representative, with the literal previous-label subset unchanged. -/
def fullErrorSourceSequence : Section15StructuralSequence parameters ell (Finset.Icc 1 s) :=
  appendErrorTerminal (normalizedSections parameters) two (terminal retained)
    (terminal_member retained) included choice

private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData
  (fullErrorSourceSequence two retained previous included choice)

private def includePiece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩

private theorem lower_piece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((fullErrorSourceSequence two retained previous included choice).pieces
      (includePiece (ell := ell) piece)).1 = ((prior two previous choice).pieces piece).1 := by
  unfold fullErrorSourceSequence appendErrorTerminal
  rw [section15ExceptionalSequence_piece_lower _ _ _ _ _ _ _ _ _ _ _ (by
    have bounded := (Finset.mem_Icc.mp piece.2).2
    change piece.1 < ell.1
    omega)]
  rfl

private theorem top_piece :
    ((fullErrorSourceSequence two retained previous included choice).pieces
      (equation587TerminalPositiveLayer ell)).1 = terminal retained := by
  unfold fullErrorSourceSequence appendErrorTerminal
  exact section15ExceptionalSequence_piece_terminal _ _ _ _ _ _ _ _ _ _

private theorem lower_root (index : CumulantLayerIndex (ell.1 - 1)) :
    (fullErrorSourceSequence two retained previous included choice).roots
      ⟨index.1, Finset.mem_Icc.mpr
        ⟨Nat.zero_le _, (Finset.mem_Icc.mp index.2).2.trans (Nat.sub_le _ _)⟩⟩ =
      (prior two previous choice).roots index := by
  change (if lower : index.1 ≤ ell.1 - 1 then _ else Finset.Icc 1 s) = _
  rw [dite_eq_left (Finset.mem_Icc.mp index.2).2]
  rfl

private theorem top_previous :
    (fullErrorSourceSequence two retained previous included choice).roots
      (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) = previous := by
  change (if lower : ell.1 - 1 ≤ ell.1 - 1 then _ else Finset.Icc 1 s) = _
  rw [dite_eq_left le_rfl]
  exact (prior two previous choice).terminalRoot_eq

private def equalIso {first second : LabeledMolecule} (same : first = second) :
    MoleculeDataIso first.data second.data := by
  subst second
  exact MoleculeDataIso.refl first.data

private theorem equalIso_labels {first second : LabeledMolecule} (same : first = second)
    (line : first.data.incidence.Line) :
    second.labels ((equalIso same).incidenceIso.lineEquiv line) = first.labels line := by
  subst second
  rfl

private def lowerIso (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :=
  equalIso (lower_piece two retained previous included choice piece).symm

private def topIso := equalIso (top_piece two retained previous included choice).symm

private theorem lowerIso_labels (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : ((prior two previous choice).pieces piece).1.data.incidence.Line) :
    ((fullErrorSourceSequence two retained previous included choice).pieces (includePiece piece)).1.labels
      ((lowerIso two retained previous included choice piece).incidenceIso.lineEquiv line) =
        ((prior two previous choice).pieces piece).1.labels line :=
  equalIso_labels (lower_piece two retained previous included choice piece).symm line

private theorem topIso_labels (line : (terminal retained).data.incidence.Line) :
    ((fullErrorSourceSequence two retained previous included choice).pieces (equation587TerminalPositiveLayer ell)).1.labels
      ((topIso two retained previous included choice).incidenceIso.lineEquiv line) =
        (terminal retained).labels line :=
  equalIso_labels (top_piece two retained previous included choice).symm line

private def lowerRaw (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : ((prior two previous choice).pieces piece).1.data.incidence.Line) :
    (whole two retained previous included choice).incidence.Line :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (fullErrorSourceSequence two retained previous included choice)
    (includePiece piece) ((lowerIso two retained previous included choice piece).incidenceIso.lineEquiv line)

private def topRaw (line : (terminal retained).data.incidence.Line) :
    (whole two retained previous included choice).incidence.Line :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (fullErrorSourceSequence two retained previous included choice)
    (equation587TerminalPositiveLayer ell) ((topIso two retained previous included choice).incidenceIso.lineEquiv line)

private def lowerEmbedding (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    Fin ((prior two previous choice).pieces piece).1.data.incidence.lineCount ↪
      Fin (whole two retained previous included choice).incidence.lineCount :=
  ⟨fun particle => (lowerRaw two retained previous included choice piece ⟨particle⟩).val, by
    intro first second equal
    have rawEqual : lowerRaw two retained previous included choice piece ⟨first⟩ =
        lowerRaw two retained previous included choice piece ⟨second⟩ := Identity.equivFin.injective equal
    have lineEqual := (Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective
      (fullErrorSourceSequence two retained previous included choice) (includePiece piece)) rawEqual
    exact congrArg (fun line => line.val)
      ((lowerIso two retained previous included choice piece).incidenceIso.lineEquiv.injective lineEqual)⟩

private def topEmbedding : Fin (terminal retained).data.incidence.lineCount ↪
    Fin (whole two retained previous included choice).incidence.lineCount :=
  ⟨fun particle => (topRaw two retained previous included choice ⟨particle⟩).val, by
    intro first second equal
    have rawEqual : topRaw two retained previous included choice ⟨first⟩ =
        topRaw two retained previous included choice ⟨second⟩ := Identity.equivFin.injective equal
    have lineEqual := (Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective
      (fullErrorSourceSequence two retained previous included choice)
      (equation587TerminalPositiveLayer ell)) rawEqual
    exact congrArg (fun line => line.val)
      ((topIso two retained previous included choice).incidenceIso.lineEquiv.injective lineEqual)⟩


private theorem lower_raw_interface
    (current next : PositiveCumulantLayerIndex (ell.1 - 1))
    (adjacent : current.1 + 1 = next.1)
    (root : RootLine ((prior two previous choice).pieces current).1.data.layers) :
    lowerRaw two retained previous included choice current root.1 =
      lowerRaw two retained previous included choice next
        ((prior two previous choice).interfaceLineEquiv current next adjacent root).1 := by
  let S := fullErrorSourceSequence two retained previous included choice
  let named := (lowerIso two retained previous included choice current).rootLineEquiv root
  have same :
      (S.interfaceLineEquiv (includePiece current) (includePiece next) adjacent named).1 =
        (lowerIso two retained previous included choice next).incidenceIso.lineEquiv
          ((prior two previous choice).interfaceLineEquiv current next adjacent root).1 := by
    apply (S.pieces (includePiece next)).1.labels.injective
    rw [S.interfaceLineEquiv_label]
    change (S.pieces (includePiece current)).1.labels
        ((lowerIso two retained previous included choice current).incidenceIso.lineEquiv root.1) = _
    exact (lowerIso_labels two retained previous included choice current root.1).trans
      (((prior two previous choice).interfaceLineEquiv_label current next adjacent root).symm.trans
        (lowerIso_labels two retained previous included choice next
          ((prior two previous choice).interfaceLineEquiv current next adjacent root).1).symm)
  have step := congrArg (Section15StructuralEngine.equation588PushoutLineEquivIdentity S)
    (Section15StructuralEngine.equation588PushoutLineMk_interface_eq S (includePiece current) (includePiece next) adjacent named)
  change lowerRaw two retained previous included choice current root.1 = _ at step
  rw [same] at step
  exact step

private theorem lower_nonroot_absent
    (earlier later : PositiveCumulantLayerIndex (ell.1 - 1)) (ordered : earlier.1 < later.1)
    (line : NonrootLine ((prior two previous choice).pieces earlier).1.data.layers) :
    (lowerRaw two retained previous included choice earlier line.1).val ∉
      Set.range (lowerEmbedding two retained previous included choice later) := by
  rintro ⟨particle, named⟩
  have same : lowerRaw two retained previous included choice later ⟨particle⟩ =
      lowerRaw two retained previous included choice earlier line.1 := Identity.equivFin.injective named
  let S := fullErrorSourceSequence two retained previous included choice
  let layers := (whole two retained previous included choice).layers
  let first := (lowerIso two retained previous included choice earlier).incidenceIso.lineEquiv line.1
  let second := (lowerIso two retained previous included choice later).incidenceIso.lineEquiv ⟨particle⟩
  have atEarlier := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt S (includePiece earlier) first
  have atLater := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt S (includePiece later) second
  change layers.LineOccursAt (lowerRaw two retained previous included choice later ⟨particle⟩)
    (Section15StructuralEngine.equation588CandidatePieceLayer (includePiece later)) at atLater
  rw [same] at atLater
  have old := (layers.lineOccursAt_iff_endpointIndex _ _).mp atEarlier
  have new := (layers.lineOccursAt_iff_endpointIndex _ _).mp atLater
  have crossing : layers.LineCrossesAt (lowerRaw two retained previous included choice earlier line.1)
      (Section15StructuralEngine.equation588CandidatePieceLayer (includePiece earlier)) := by
    apply (layers.lineCrossesAt_iff_endpointIndex _ _).mpr
    refine ⟨old.1, ?_⟩
    change earlier.1 + 1 ≤ _
    have endBound : later.1 ≤ (layers.finishLayer
      (lowerRaw two retained previous included choice earlier line.1)).endpointIndex := new.2
    omega
  have rooted := (Section15StructuralEngine.equation588PieceLineToCandidateRaw_crosses_iff_isRoot S
    (includePiece earlier) first).mp crossing
  exact line.2 ((lowerIso two retained previous included choice earlier).isRootLine_iff line.1 |>.mp rooted)

private theorem lower_birth_absent
    (current later : PositiveCumulantLayerIndex (ell.1 - 1)) (ordered : current.1 < later.1)
    (line : ((prior two previous choice).pieces later).1.data.incidence.Line)
    (born : ((prior two previous choice).pieces later).1.labels line ∉
      (prior two previous choice).roots (equation587PreviousRootIndex later)) :
    (lowerRaw two retained previous included choice later line).val ∉
      Set.range (lowerEmbedding two retained previous included choice current) := by
  rintro ⟨particle, named⟩
  have same : lowerRaw two retained previous included choice current ⟨particle⟩ =
      lowerRaw two retained previous included choice later line := Identity.equivFin.injective named
  let S := fullErrorSourceSequence two retained previous included choice
  let mapped := (lowerIso two retained previous included choice later).incidenceIso.lineEquiv line
  have notPrevious : (S.pieces (includePiece later)).1.labels mapped ∉
      S.roots (equation587PreviousRootIndex (includePiece later)) := by
    intro member
    apply born
    have named := lowerIso_labels two retained previous included choice later line
    have labelRead : ((prior two previous choice).pieces later).1.labels line ∈
        S.roots (equation587PreviousRootIndex (includePiece later)) :=
      Eq.mp (congrArg (fun label => label ∈ S.roots
        (equation587PreviousRootIndex (includePiece later))) named) member
    exact Eq.mp (congrArg (fun roots => ((prior two previous choice).pieces later).1.labels line ∈ roots)
      (lower_root two retained previous included choice (equation587PreviousRootIndex later))) labelRead
  have birth := structuralRetainedPiece_startLayer S (includePiece later) mapped notPrevious
  have occurring := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt S (includePiece current)
    ((lowerIso two retained previous included choice current).incidenceIso.lineEquiv ⟨particle⟩)
  change (whole two retained previous included choice).layers.LineOccursAt
    (lowerRaw two retained previous included choice current ⟨particle⟩)
    (Section15StructuralEngine.equation588CandidatePieceLayer (includePiece current)) at occurring
  rw [same] at occurring
  have before : ((whole two retained previous included choice).layers.startLayer
      (lowerRaw two retained previous included choice later line)).1 ≤ current.1 := occurring.1
  change ((whole two retained previous included choice).layers.startLayer
      (lowerRaw two retained previous included choice later line)).1 = later.1 at birth
  omega


private abbrev lowerMarked (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :=
  equation587PieceMarked (prior two previous choice) piece
private def rootIndex (n : ℕ) (bounded : n ≤ (ell.1 - 1)) : CumulantLayerIndex (ell.1 - 1) :=
  ⟨n, Finset.mem_Icc.mpr ⟨Nat.zero_le n, bounded⟩⟩
private def pieceIndex (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1)) : PositiveCumulantLayerIndex (ell.1 - 1) :=
  ⟨n + 1, Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), bounded⟩⟩

private def project {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount :=
  fun particle => z ((lowerRaw two retained previous included choice piece ⟨particle⟩).val)

private def insert {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    Configuration d (whole two retained previous included choice).incidence.lineCount :=
  insertConfiguration (lowerEmbedding two retained previous included choice piece) localInput z

private theorem insert_on {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount)
    (line : ((prior two previous choice).pieces piece).1.data.incidence.Line) :
    insert two retained previous included choice piece localInput z (lowerRaw two retained previous included choice piece line).val = localInput line.val := by
  change insertConfiguration (lowerEmbedding two retained previous included choice piece) localInput z
    (lowerEmbedding two retained previous included choice piece line.val) = localInput line.val
  rw [insertConfiguration, dite_eq_left ⟨line.val, rfl⟩]
  exact congrArg localInput
    ((Equiv.ofInjective (lowerEmbedding two retained previous included choice piece) (lowerEmbedding two retained previous included choice piece).injective).symm_apply_apply line.val)

private theorem project_insert {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    project two retained previous included choice piece (insert two retained previous included choice piece localInput z) = localInput := by
  funext particle
  exact insert_on two retained previous included choice piece localInput z ⟨particle⟩

private def rootNames (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    RootLine ((prior two previous choice).pieces piece).1.data.layers ≃
      {label : ℕ // label ∈ (prior two previous choice).roots (equation587CurrentRootIndex piece)} :=
  (LineLabeling.rootLineEquivRootLabelSet ((prior two previous choice).pieces piece).1).trans
    (Equiv.subtypeEquivRight (fun label => by rw [(prior two previous choice).piece_rootLabelSet_eq piece]))

private def currentRead {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    LabelConfiguration d ((prior two previous choice).roots (equation587CurrentRootIndex piece)) :=
  fun label => z (lowerRaw two retained previous included choice piece ((rootNames two previous choice piece).symm label).1).val

private def nonrootRead {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    MoleculeNonrootConfiguration d ((prior two previous choice).pieces piece).1.data :=
  fun line => z (lowerRaw two retained previous included choice piece line.1).val

private theorem project_assemble {d : ℕ} (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    assembleMoleculeConfiguration Identity.equivFin
      (definition514RootConfigurationOfLabels d (lowerMarked two previous choice piece) (currentRead two retained previous included choice piece z),
        nonrootRead two retained previous included choice piece z) = project two retained previous included choice piece z := by
  funext particle
  let line : ((prior two previous choice).pieces piece).1.data.incidence.Line := ⟨particle⟩
  by_cases rooted : ((prior two previous choice).pieces piece).1.data.layers.IsRootLine line
  · have read := assembleMoleculeConfiguration_root_apply Identity.equivFin
      (definition514RootConfigurationOfLabels d (lowerMarked two previous choice piece) (currentRead two retained previous included choice piece z))
      (nonrootRead two retained previous included choice piece z) ⟨line, rooted⟩
    refine read.trans ?_
    change z (lowerRaw two retained previous included choice piece ((rootNames two previous choice piece).symm
      (rootNames two previous choice piece ⟨line, rooted⟩)).1).val = z (lowerRaw two retained previous included choice piece line).val
    rw [Equiv.symm_apply_apply]
  · exact assembleMoleculeConfiguration_nonroot_apply Identity.equivFin
      (definition514RootConfigurationOfLabels d (lowerMarked two previous choice piece) (currentRead two retained previous included choice piece z))
      (nonrootRead two retained previous included choice piece z) ⟨line, rooted⟩

private theorem currentRead_insert {d : ℕ}
    (current next : PositiveCumulantLayerIndex (ell.1 - 1)) (adjacent : current.1 + 1 = next.1)
    (localInput : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount)
    (label : {label : ℕ // label ∈ (prior two previous choice).roots (equation587CurrentRootIndex current)}) :
    currentRead two retained previous included choice current (insert two retained previous included choice next localInput z) label =
      definition514MarkedLabelConfigurationOfFull d (lowerMarked two previous choice next) localInput
        ⟨label.1, by
          change label.1 ∈ (prior two previous choice).roots (equation587PreviousRootIndex next)
          rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
          exact label.2⟩ := by
  let line := (rootNames two previous choice current).symm label
  let matched := (prior two previous choice).interfaceLineEquiv current next adjacent line
  let previousLabel : {label : ℕ // label ∈ (lowerMarked two previous choice next).previousLabels} :=
    ⟨label.1, by
      change label.1 ∈ (prior two previous choice).roots (equation587PreviousRootIndex next)
      rw [← equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent]
      exact label.2⟩
  have lineLabel : ((prior two previous choice).pieces current).1.labels line.1 = label.1 :=
    congrArg Subtype.val ((rootNames two previous choice current).apply_symm_apply label)
  have matchedLabel : ((prior two previous choice).pieces next).1.labels matched.1 = label.1 :=
    ((prior two previous choice).interfaceLineEquiv_label current next adjacent line).trans lineLabel
  have sameLine : matched.1 = definition514MarkedLineOfPreviousLabel (lowerMarked two previous choice next) previousLabel :=
    ((prior two previous choice).pieces next).1.labels.injective
      (matchedLabel.trans (definition514MarkedLineOfPreviousLabel_label (lowerMarked two previous choice next) previousLabel).symm)
  have sameRaw : lowerRaw two retained previous included choice current line.1 = lowerRaw two retained previous included choice next matched.1 :=
    lower_raw_interface two retained previous included choice current next adjacent line
  change insert two retained previous included choice next localInput z (lowerRaw two retained previous included choice current line.1).val = _
  rw [sameRaw, insert_on, sameLine]
  rfl


include retained included in
private theorem previous_positive : ∀ label ∈ previous, 1 ≤ label := by
  intro label member
  obtain ⟨line, named⟩ := ((terminal retained).labels.mem_labelSet label).mp (included member)
  rw [← named]
  exact (Finset.mem_Icc.mp (fullErrorRetained_labelBounds retained line)).1

variable (full : ∀ piece, ((prior two previous choice).pieces piece).1.data.IsFull)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (ell := previousLayer two) (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)
private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History (n : ℕ) (bounded : n ≤ (ell.1 - 1)) :=
  historyCarrier (geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary n bounded)

private def historyRead : (n : ℕ) → (bounded : n ≤ (ell.1 - 1)) →
    Configuration d (whole two retained previous included choice).incidence.lineCount →
      History two retained previous included choice full hd positive tau fA boundary n bounded
  | 0, _ => fun _ => PUnit.unit
  | n + 1, bounded => fun z =>
      (nonrootRead two retained previous included choice (pieceIndex (ell := ell) n bounded) z,
        historyRead n ((Nat.le_succ n).trans bounded) z)

private def rootRead : (n : ℕ) → (bounded : n ≤ (ell.1 - 1)) →
    Configuration d (whole two retained previous included choice).incidence.lineCount →
      LabelConfiguration d ((prior two previous choice).roots (rootIndex (ell := ell) n bounded))
  | 0, _ => fun z => definition514MarkedLabelConfigurationOfFull d
      (lowerMarked two previous choice (equation588FirstPositiveLayer (previousLayer two))) (project two retained previous included choice (equation588FirstPositiveLayer (previousLayer two)) z)
  | n + 1, bounded => currentRead two retained previous included choice (pieceIndex (ell := ell) n bounded)

private theorem historyRead_insert (n : ℕ) (bounded : n ≤ (ell.1 - 1))
    (later : PositiveCumulantLayerIndex (ell.1 - 1)) (ordered : n < later.1)
    (localInput : Configuration d ((prior two previous choice).pieces later).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    historyRead two retained previous included choice full hd positive tau fA boundary n bounded
        (insert two retained previous included choice later localInput z) =
      historyRead two retained previous included choice full hd positive tau fA boundary n bounded z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      apply Prod.ext
      · funext line
        exact dite_eq_right (lower_nonroot_absent two retained previous included choice (pieceIndex (ell := ell) n bounded) later ordered line)
      · exact ih ((Nat.le_succ n).trans bounded) (Nat.lt_trans (Nat.lt_succ_self n) ordered)

private theorem rootRead_insert (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    rootRead two retained previous included choice n ((Nat.le_succ n).trans bounded) (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      definition514MarkedLabelConfigurationOfFull d (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)) localInput := by
  cases n with
  | zero =>
      change definition514MarkedLabelConfigurationOfFull d (lowerMarked two previous choice (pieceIndex (ell := ell) 0 bounded))
        (project two retained previous included choice (pieceIndex (ell := ell) 0 bounded) (insert two retained previous included choice (pieceIndex (ell := ell) 0 bounded) localInput z)) = _
      rw [project_insert]
  | succ n =>
      funext label
      exact currentRead_insert two retained previous included choice (pieceIndex (ell := ell) n ((Nat.le_succ (n + 1)).trans bounded))
        (pieceIndex (ell := ell) (n + 1) bounded) rfl localInput z label

private def birthFactor (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ line : {line : ((prior two previous choice).pieces piece).1.data.incidence.Line //
      ((prior two previous choice).pieces piece).1.labels line ∉ (prior two previous choice).roots (equation587PreviousRootIndex piece)},
    |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) (z (lowerRaw two retained previous included choice piece line.1).val)|

private def futureFactor (n : ℕ) (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex (ell.1 - 1), if n < piece.1 then birthFactor two retained previous included choice tau fA piece z else 1

private theorem futureFactor_insert (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    futureFactor two retained previous included choice tau fA (n + 1) (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      futureFactor two retained previous included choice tau fA (n + 1) z := by
  apply Finset.prod_congr rfl
  intro later _
  by_cases after : n + 1 < later.1
  · rw [ite_eq_left after, ite_eq_left after]
    apply Finset.prod_congr rfl
    intro line _
    have unchanged : insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z (lowerRaw two retained previous included choice later line.1).val =
        z (lowerRaw two retained previous included choice later line.1).val :=
      dite_eq_right (lower_birth_absent two retained previous included choice (pieceIndex (ell := ell) n bounded) later after line.1 line.2)
    rw [unchanged]
  · rw [ite_eq_right after, ite_eq_right after]

private theorem futureFactor_step (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    futureFactor two retained previous included choice tau fA n z = birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) z *
      futureFactor two retained previous included choice tau fA (n + 1) z := by
  have each (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
      (if n < piece.1 then birthFactor two retained previous included choice tau fA piece z else 1) =
        (if piece = pieceIndex (ell := ell) n bounded then birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) z else 1) *
          (if n + 1 < piece.1 then birthFactor two retained previous included choice tau fA piece z else 1) := by
    by_cases same : piece = pieceIndex (ell := ell) n bounded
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
  ∏ piece : PositiveCumulantLayerIndex (ell.1 - 1),
    if piece.1 ≤ n then associatedIntegralEpsilonFactor d ((prior two previous choice).pieces piece).1.data epsilon else 1

private theorem epsilonPrefix_zero : epsilonPrefix (d := d) two previous choice epsilon 0 = 1 := by
  apply Finset.prod_eq_one
  intro piece _
  have positivePiece := (Finset.mem_Icc.mp piece.2).1
  exact ite_eq_right (by omega)

private theorem epsilonPrefix_step (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1)) :
    epsilonPrefix (d := d) two previous choice epsilon (n + 1) =
      associatedIntegralEpsilonFactor d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data epsilon *
        epsilonPrefix (d := d) two previous choice epsilon n := by
  have each (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
      (if piece.1 ≤ n + 1 then associatedIntegralEpsilonFactor d ((prior two previous choice).pieces piece).1.data epsilon else 1) =
      (if piece = pieceIndex (ell := ell) n bounded then
        associatedIntegralEpsilonFactor d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data epsilon else 1) *
      (if piece.1 ≤ n then associatedIntegralEpsilonFactor d ((prior two previous choice).pieces piece).1.data epsilon else 1) := by
    by_cases same : piece = pieceIndex (ell := ell) n bounded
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


private def literalInput (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  initialForestInput (forest (ell := previousLayer two) (normalizedSections parameters) choice)
    epsilon fA boundary (rootRead two retained previous included choice 0 (Nat.zero_le _) z) *
      futureFactor two retained previous included choice tau fA 0 z

private def operatorPrefix : (n : ℕ) → (bounded : n ≤ ell.1 - 1) →
    Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ
  | 0, _ => literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary
  | n + 1, bounded => fun z =>
      geometricUnsignedOperator
        (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice))
          full (pieceIndex (ell := ell) n bounded)) Identity.equivFin hd positive tau
        (fun localInput => operatorPrefix n ((Nat.le_succ n).trans bounded)
          (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z))
        (project two retained previous included choice (pieceIndex (ell := ell) n bounded) z)
private theorem birthFactor_insert (n : ℕ) (bounded : n + 1 ≤ (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces (pieceIndex (ell := ell) n bounded)).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    birthFactor two retained previous included choice tau fA (pieceIndex (ell := ell) n bounded) (insert two retained previous included choice (pieceIndex (ell := ell) n bounded) localInput z) =
      ∏ line : (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.data.incidence.Line,
        if (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.labels line ∈
          (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).previousLabels then 1
        else |fA ((n : ℝ≥0) * tau.1) (localInput line.val)| := by
  unfold birthFactor
  simp only [insert_on]
  symm
  let selected := fun line : (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.data.incidence.Line =>
    (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.labels line ∈
      (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).previousLabels
  let value := fun line : (lowerMarked two previous choice (pieceIndex (ell := ell) n bounded)).molecule.1.data.incidence.Line =>
    if selected line then (1 : ℝ) else |fA ((n : ℝ≥0) * tau.1) (localInput line.val)|
  change (∏ line, value line) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype selected value]
  have selectedOne : (∏ line : {line // selected line}, value line.1) = 1 :=
    Finset.prod_eq_one (fun line _ => ite_eq_left line.2)
  rw [selectedOne, one_mul]
  exact Finset.prod_congr rfl (fun line _ => ite_eq_right line.2)

private theorem native_scale (piece : PositiveCumulantLayerIndex (ell.1 - 1)) (left right : ℝ)
    (density : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount → ℝ)
    (output : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount) :
    geometricUnsignedOperator (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece)
      Identity.equivFin hd positive tau (fun initial => left * density initial * right) output =
    left * geometricUnsignedOperator (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece)
      Identity.equivFin hd positive tau density output * right := by
  let deleted : AllODeletedCMolecule ((prior two previous choice).pieces piece).1.data :=
    section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece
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

private theorem native_right_scale (piece : PositiveCumulantLayerIndex (ell.1 - 1)) (right : ℝ)
    (density : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount → ℝ)
    (output : Configuration d ((prior two previous choice).pieces piece).1.data.incidence.lineCount) :
    geometricUnsignedOperator
        (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece)
        Identity.equivFin hd positive tau (fun initial => density initial * right) output =
      geometricUnsignedOperator
        (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece)
        Identity.equivFin hd positive tau density output * right := by
  let native := geometricUnsignedOperator
    (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece)
    Identity.equivFin hd positive tau
  have scale := native_scale two previous choice full hd positive tau piece 1 right density output
  have input : (fun initial => 1 * density initial * right) =
      (fun initial => density initial * right) :=
    funext (fun initial => congrArg (fun value => value * right) (one_mul (density initial)))
  exact (congrArg (fun input => native input output) input).symm.trans
    (scale.trans (congrArg (fun value => value * right) (one_mul (native density output))))

private theorem prefix_read (n : ℕ) (bounded : n ≤ (ell.1 - 1))
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    epsilonPrefix (d := d) two previous choice epsilon n *
        operatorPrefix two retained previous included choice full hd positive tau fA boundary n bounded z =
      geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary n bounded
        (rootRead two retained previous included choice n bounded z, historyRead two retained previous included choice full hd positive tau fA boundary n bounded z) *
      futureFactor two retained previous included choice tau fA n z := by
  induction n generalizing z with
  | zero =>
      rw [epsilonPrefix_zero, one_mul]
      rfl
  | succ n ih =>
      let next := pieceIndex (ell := ell) n bounded
      let lower : n ≤ (ell.1 - 1) := (Nat.le_succ n).trans bounded
      let priorOperator := operatorPrefix two retained previous included choice full hd positive tau fA boundary n lower
      let ePrevious := epsilonPrefix (d := d) two previous choice epsilon n
      let eCurrent := associatedIntegralEpsilonFactor d ((prior two previous choice).pieces next).1.data epsilon
      let remaining := futureFactor two retained previous included choice tau fA (n + 1) z
      let density : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount → ℝ :=
        definition514MarkedEquation542Input d (lowerMarked two previous choice next)
        (fun point => |fA ((n : ℝ≥0) * tau.1) point|)
        (fun previousRoot => geometricHistoryKernel (ell := previousLayer two) choice full (previous_positive retained previous included) hd positive tau fA boundary n lower
          (previousRoot, historyRead two retained previous included choice full hd positive tau fA boundary n lower z))
      have densityRead (localInput : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount) :
          ePrevious * priorOperator (insert two retained previous included choice next localInput z) = density localInput * remaining := by
        have read := ih lower (insert two retained previous included choice next localInput z)
        rw [historyRead_insert two retained previous included choice full hd positive tau fA boundary n lower next
          (Nat.lt_succ_self n), rootRead_insert two retained previous included choice n bounded] at read
        rw [futureFactor_step two retained previous included choice tau fA n bounded,
          futureFactor_insert two retained previous included choice tau fA n bounded, birthFactor_insert two retained previous included choice tau fA n bounded] at read
        change ePrevious * priorOperator (insert two retained previous included choice next localInput z) = _ at read
        rw [read]
        dsimp only [density, definition514MarkedEquation542Input, remaining]
        ring
      let native : (Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount → ℝ) →
          Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount → ℝ :=
        geometricUnsignedOperator
          (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full next) Identity.equivFin hd positive tau
      have scalePrevious : ePrevious * native (fun localInput => priorOperator (insert two retained previous included choice next localInput z))
          (project two retained previous included choice next z) =
          native (fun localInput => ePrevious * priorOperator (insert two retained previous included choice next localInput z)) (project two retained previous included choice next z) := by
        have scale := native_scale two previous choice full hd positive tau next ePrevious 1
          (fun localInput => priorOperator (insert two retained previous included choice next localInput z)) (project two retained previous included choice next z)
        change native (fun localInput => ePrevious * priorOperator (insert two retained previous included choice next localInput z) * 1)
          (project two retained previous included choice next z) =
          ePrevious * native (fun localInput => priorOperator (insert two retained previous included choice next localInput z)) (project two retained previous included choice next z) * 1 at scale
        simpa only [mul_one] using scale.symm
      have scaleRemaining : native (fun localInput => density localInput * remaining) (project two retained previous included choice next z) =
          native density (project two retained previous included choice next z) * remaining := by
        have scale := native_scale two previous choice full hd positive tau next 1 remaining density (project two retained previous included choice next z)
        change native (fun localInput => 1 * density localInput * remaining) (project two retained previous included choice next z) =
          1 * native density (project two retained previous included choice next z) * remaining at scale
        simpa only [one_mul] using scale
      have nextRead : operatorPrefix two retained previous included choice full hd positive tau fA boundary (n + 1) bounded z =
          native (fun localInput => priorOperator (insert two retained previous included choice next localInput z)) (project two retained previous included choice next z) :=
        rfl
      rw [epsilonPrefix_step two previous choice (epsilon := epsilon) n bounded, nextRead, mul_assoc, scalePrevious]
      simp_rw [densityRead]
      rw [scaleRemaining, ← mul_assoc]
      congr 1
      change eCurrent * native density (project two retained previous included choice next z) =
        eCurrent * native density (assembleMoleculeConfiguration Identity.equivFin
          (definition514RootConfigurationOfLabels d (lowerMarked two previous choice next) (currentRead two retained previous included choice next z),
            nonrootRead two retained previous included choice next z))
      exact congrArg (fun phases : Configuration d ((prior two previous choice).pieces next).1.data.incidence.lineCount =>
        eCurrent * native density phases) (project_assemble two retained previous included choice next z).symm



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

private theorem top_nonroot_absent
    (earlier : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : NonrootLine ((prior two previous choice).pieces earlier).1.data.layers) :
    (lowerRaw two retained previous included choice earlier line.1).val ∉
      Set.range (topEmbedding two retained previous included choice) := by
  rintro ⟨particle, named⟩
  have same : topRaw two retained previous included choice ⟨particle⟩ =
      lowerRaw two retained previous included choice earlier line.1 := Identity.equivFin.injective named
  let S := fullErrorSourceSequence two retained previous included choice
  let layers := (whole two retained previous included choice).layers
  let first := (lowerIso two retained previous included choice earlier).incidenceIso.lineEquiv line.1
  let second := (topIso two retained previous included choice).incidenceIso.lineEquiv ⟨particle⟩
  have old := (layers.lineOccursAt_iff_endpointIndex _ _).mp
    (Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt S (includePiece earlier) first)
  have atTop := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt S
    (equation587TerminalPositiveLayer ell) second
  change layers.LineOccursAt (topRaw two retained previous included choice ⟨particle⟩)
    (Section15StructuralEngine.equation588CandidatePieceLayer (equation587TerminalPositiveLayer ell)) at atTop
  rw [same] at atTop
  have new := (layers.lineOccursAt_iff_endpointIndex _ _).mp atTop
  have crossing : layers.LineCrossesAt (lowerRaw two retained previous included choice earlier line.1)
      (Section15StructuralEngine.equation588CandidatePieceLayer (includePiece earlier)) := by
    apply (layers.lineCrossesAt_iff_endpointIndex _ _).mpr
    refine ⟨old.1, ?_⟩
    change earlier.1 + 1 ≤ _
    have before := (Finset.mem_Icc.mp earlier.2).2
    have endBound : ell.1 ≤ (layers.finishLayer
      (lowerRaw two retained previous included choice earlier line.1)).endpointIndex := new.2
    omega
  have rooted := (Section15StructuralEngine.equation588PieceLineToCandidateRaw_crosses_iff_isRoot S
    (includePiece earlier) first).mp crossing
  exact line.2 ((lowerIso two retained previous included choice earlier).isRootLine_iff line.1 |>.mp rooted)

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

private theorem top_previous_raw
    (root : RootLine ((prior two previous choice).pieces
      (equation587TerminalPositiveLayer (previousLayer two))).1.data.layers) :
    lowerRaw two retained previous included choice
        (equation587TerminalPositiveLayer (previousLayer two)) root.1 =
      topRaw two retained previous included choice
        (((terminal retained).labels.linesLabeledByEquiv previous included).symm
          ⟨((prior two previous choice).pieces
            (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1, by
            have member := (rootNames two previous choice
              (equation587TerminalPositiveLayer (previousLayer two)) root).2
            change ((prior two previous choice).pieces
              (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1 ∈
              (prior two previous choice).roots
                (equation587CurrentRootIndex (equation587TerminalPositiveLayer (previousLayer two))) at member
            have rootSet : (prior two previous choice).roots
                (equation587CurrentRootIndex (equation587TerminalPositiveLayer (previousLayer two))) = previous :=
              (prior two previous choice).terminalRoot_eq
            exact Eq.mp (congrArg (fun Q => ((prior two previous choice).pieces
              (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1 ∈ Q) rootSet) member⟩).1 := by
  let S := fullErrorSourceSequence two retained previous included choice
  let current := includePiece (ell := ell) (equation587TerminalPositiveLayer (previousLayer two))
  let top := equation587TerminalPositiveLayer ell
  have adjacent : current.1 + 1 = top.1 := by dsimp [current, top, includePiece, previousLayer]; omega
  let named := (lowerIso two retained previous included choice
    (equation587TerminalPositiveLayer (previousLayer two))).rootLineEquiv root
  let target := (((terminal retained).labels.linesLabeledByEquiv previous included).symm
    ⟨((prior two previous choice).pieces
      (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1, by
      have member := (rootNames two previous choice
        (equation587TerminalPositiveLayer (previousLayer two)) root).2
      change ((prior two previous choice).pieces
        (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1 ∈
        (prior two previous choice).roots
          (equation587CurrentRootIndex (equation587TerminalPositiveLayer (previousLayer two))) at member
      have rootSet : (prior two previous choice).roots
          (equation587CurrentRootIndex (equation587TerminalPositiveLayer (previousLayer two))) = previous :=
        (prior two previous choice).terminalRoot_eq
      exact Eq.mp (congrArg (fun Q => ((prior two previous choice).pieces
        (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1 ∈ Q) rootSet) member⟩).1
  have target_label : (terminal retained).labels target =
      ((prior two previous choice).pieces
        (equation587TerminalPositiveLayer (previousLayer two))).1.labels root.1 :=
    (terminal retained).labels.linesLabeledByEquiv_symm_label previous included _
  have lineSame : (S.interfaceLineEquiv current top adjacent named).1 =
      (topIso two retained previous included choice).incidenceIso.lineEquiv target := by
    apply (S.pieces top).1.labels.injective
    rw [S.interfaceLineEquiv_label]
    change (S.pieces current).1.labels
      ((lowerIso two retained previous included choice
        (equation587TerminalPositiveLayer (previousLayer two))).incidenceIso.lineEquiv root.1) = _
    exact (lowerIso_labels two retained previous included choice
      (equation587TerminalPositiveLayer (previousLayer two)) root.1).trans
      (target_label.symm.trans (topIso_labels two retained previous included choice target).symm)
  have step := congrArg (Section15StructuralEngine.equation588PushoutLineEquivIdentity S)
    (Section15StructuralEngine.equation588PushoutLineMk_interface_eq S current top adjacent named)
  rw [lineSame] at step
  exact step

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
  rw [top_previous_raw, topInsert_on]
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

private def topBirth (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ line : {line : (terminal retained).data.incidence.Line // (terminal retained).labels line ∉ previous},
    |fA (((ell.1 - 1 : ℕ) : ℝ≥0) * tau.1) (z (topRaw two retained previous included choice line.1).val)|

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


private theorem top_birth_absent
    (current : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : (terminal retained).data.incidence.Line) (born : (terminal retained).labels line ∉ previous) :
    (topRaw two retained previous included choice line).val ∉
      Set.range (lowerEmbedding two retained previous included choice current) := by
  rintro ⟨particle, named⟩
  have same : lowerRaw two retained previous included choice current ⟨particle⟩ =
      topRaw two retained previous included choice line := Identity.equivFin.injective named
  let S := fullErrorSourceSequence two retained previous included choice
  let mapped := (topIso two retained previous included choice).incidenceIso.lineEquiv line
  have notPrevious : (S.pieces (equation587TerminalPositiveLayer ell)).1.labels mapped ∉
      S.roots (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) := by
    intro member
    apply born
    have labelRead : (terminal retained).labels line ∈
        S.roots (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) :=
      Eq.mp (congrArg (fun label => label ∈ S.roots
        (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)))
          (topIso_labels two retained previous included choice line)) member
    exact Eq.mp (congrArg (fun roots => (terminal retained).labels line ∈ roots)
      (top_previous two retained previous included choice)) labelRead
  have birth := structuralRetainedPiece_startLayer S (equation587TerminalPositiveLayer ell) mapped notPrevious
  have occurring := Section15StructuralEngine.equation588PieceLineToCandidateRaw_lineOccursAt S (includePiece current)
    ((lowerIso two retained previous included choice current).incidenceIso.lineEquiv ⟨particle⟩)
  change (whole two retained previous included choice).layers.LineOccursAt
    (lowerRaw two retained previous included choice current ⟨particle⟩)
    (Section15StructuralEngine.equation588CandidatePieceLayer (includePiece current)) at occurring
  rw [same] at occurring
  have before : ((whole two retained previous included choice).layers.startLayer
      (topRaw two retained previous included choice line)).1 ≤ current.1 := occurring.1
  change ((whole two retained previous included choice).layers.startLayer
      (topRaw two retained previous included choice line)).1 = ell.1 at birth
  have currentBound := (Finset.mem_Icc.mp current.2).2
  omega

private theorem topBirth_lowerInsert (current : PositiveCumulantLayerIndex (ell.1 - 1))
    (localInput : Configuration d ((prior two previous choice).pieces current).1.data.incidence.lineCount)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    topBirth two retained previous included choice tau fA
        (insert two retained previous included choice current localInput z) =
      topBirth two retained previous included choice tau fA z := by
  apply Finset.prod_congr rfl
  intro line _
  have unchanged : insert two retained previous included choice current localInput z
      (topRaw two retained previous included choice line.1).val =
        z (topRaw two retained previous included choice line.1).val :=
    dite_eq_right (top_birth_absent two retained previous included choice current line.1 line.2)
  rw [unchanged]

include full in
/-- The appended sequence is full because precisely its original pieces are full. -/
theorem fullErrorSourceSequence_isFull (piece : PositiveCumulantLayerIndex ell.1) :
    ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.data.IsFull := by
  by_cases lower : piece.1 < ell.1
  · let old : PositiveCumulantLayerIndex (ell.1 - 1) :=
      ⟨piece.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp piece.2).1, by omega⟩⟩
    have same : piece = includePiece old := Subtype.ext rfl
    rw [same, lower_piece]
    exact full old
  · have same : piece = equation587TerminalPositiveLayer ell :=
      Subtype.ext (by have bound := (Finset.mem_Icc.mp piece.2).2; change piece.1 = ell.1; omega)
    rw [same, top_piece]
    exact (fullErrorRetainedRepresentative_conditions retained).2

private def transportedEmbedding (piece : PositiveCumulantLayerIndex ell.1)
    {M : LabeledMolecule}
    (same : ((fullErrorSourceSequence two retained previous included choice).pieces piece).1 = M) :
    Fin M.data.incidence.lineCount ↪ Fin (whole two retained previous included choice).incidence.lineCount :=
  ⟨fun particle => (Section15StructuralEngine.equation588PieceLineToCandidateRaw
    (fullErrorSourceSequence two retained previous included choice) piece
    ((equalIso same.symm).incidenceIso.lineEquiv ⟨particle⟩)).val, by
      intro first second equal
      have equalLine := Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective
        (fullErrorSourceSequence two retained previous included choice) piece
        (Identity.equivFin.injective equal)
      exact congrArg (fun line => line.val) ((equalIso same.symm).incidenceIso.lineEquiv.injective equalLine)⟩

private theorem piece_read (piece : PositiveCumulantLayerIndex ell.1)
    {M : LabeledMolecule}
    (same : ((fullErrorSourceSequence two retained previous included choice).pieces piece).1 = M)
    (Mfull : M.data.IsFull)
    (density : Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    pieceUnsignedOperator (fullErrorSourceSequence two retained previous included choice) piece
      (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
        (fullErrorSourceSequence_isFull two retained previous included choice full) piece)
      Identity.equivFin Identity.equivFin hd positive tau density z =
      geometricUnsignedOperator
        (Classical.choice (allODeletedCMolecule_nonempty_of_isFull M.data M.wellFormed Mfull))
        Identity.equivFin hd positive tau
        (fun localInput => density (insertConfiguration
          (transportedEmbedding two retained previous included choice piece same) localInput z))
        (fun particle => z (transportedEmbedding two retained previous included choice piece same particle)) := by
  subst M
  exact pieceUnsignedOperator_readback
    (fullErrorSourceSequence two retained previous included choice) piece
    (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
      (fullErrorSourceSequence_isFull two retained previous included choice full) piece)
    Identity.equivFin Identity.equivFin hd positive tau density z

private def sourceInputOnWhole
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  literalInput two retained previous included choice (epsilon := epsilon) tau fA boundary z *
    topBirth two retained previous included choice tau fA z

private def actualPrefix : (n : ℕ) → (bounded : n ≤ ell.1 - 1) →
    Configuration d (whole two retained previous included choice).incidence.lineCount → ℝ
  | 0, _ => sourceInputOnWhole two retained previous included choice (epsilon := epsilon) tau fA boundary
  | n + 1, bounded => pieceUnsignedOperator
      (fullErrorSourceSequence two retained previous included choice) (includePiece (pieceIndex (ell := ell) n bounded))
      (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
        (fullErrorSourceSequence_isFull two retained previous included choice full) (includePiece (pieceIndex (ell := ell) n bounded)))
      Identity.equivFin Identity.equivFin hd positive tau (actualPrefix n ((Nat.le_succ n).trans bounded))

private theorem actualPrefix_read (n : ℕ) (bounded : n ≤ ell.1 - 1)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    actualPrefix two retained previous included choice full hd positive tau fA boundary n bounded z =
      operatorPrefix two retained previous included choice full hd positive tau fA boundary n bounded z *
        topBirth two retained previous included choice tau fA z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
      let piece := pieceIndex (ell := ell) n bounded
      have read := piece_read two retained previous included choice full hd positive tau
        (includePiece piece) (lower_piece two retained previous included choice piece) (full piece)
        (actualPrefix two retained previous included choice full hd positive tau fA boundary
          n ((Nat.le_succ n).trans bounded)) z
      change actualPrefix two retained previous included choice full hd positive tau fA boundary (n + 1) bounded z =
        geometricUnsignedOperator
          (section5FullSourcePieceDeletion (Section15StructuralSequence.ofRegular (prior two previous choice)) full piece)
          Identity.equivFin hd positive tau
          (fun localInput => actualPrefix two retained previous included choice full hd positive tau fA boundary
            n ((Nat.le_succ n).trans bounded) (insert two retained previous included choice piece localInput z))
          (project two retained previous included choice piece z) at read
      rw [read]
      simp_rw [ih, topBirth_lowerInsert]
      exact native_right_scale two previous choice full hd positive tau piece
        (topBirth two retained previous included choice tau fA z)
        (fun localInput => operatorPrefix two retained previous included choice full hd positive tau fA boundary
          n ((Nat.le_succ n).trans bounded) (insert two retained previous included choice piece localInput z))
        (project two retained previous included choice piece z)

private theorem actualPrefix_fold (n : ℕ) (bounded : n ≤ ell.1 - 1) :
    actualPrefix two retained previous included choice full hd positive tau fA boundary n bounded =
      (List.ofFn (fun index : Fin n => pieceUnsignedOperator
        (fullErrorSourceSequence two retained previous included choice)
        (includePiece (pieceIndex (ell := ell) index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded))))
        (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
          (fullErrorSourceSequence_isFull two retained previous included choice full)
          (includePiece (pieceIndex (ell := ell) index.1 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le index.2 bounded)))))
        Identity.equivFin Identity.equivFin hd positive tau)).foldl
        (fun density operator => operator density)
        (sourceInputOnWhole two retained previous included choice (epsilon := epsilon) tau fA boundary) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      change pieceUnsignedOperator _ _ _ _ _ _ _ _
        (actualPrefix two retained previous included choice full hd positive tau fA boundary
          n ((Nat.le_succ n).trans bounded)) = _
      rw [ih]
      rfl

/-- Original terminal roots, original terminal nonroots, and the original
recursive PAPER history, all read from the same appended whole configuration. -/
def fullErrorSourceHistoryCoordinates
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    MoleculeRootConfiguration d (terminal retained).data ×
      (MoleculeNonrootConfiguration d (terminal retained).data ×
        History two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl) :=
  (fun root => z (topRaw two retained previous included choice root.1).val,
    (fun line => z (topRaw two retained previous included choice line.1).val,
      historyRead two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl z))

private theorem top_assemble
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    assembleMoleculeConfiguration Identity.equivFin
      ((fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1,
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.1) =
      topProject two retained previous included choice z := by
  funext particle
  let line : (terminal retained).data.incidence.Line := ⟨particle⟩
  by_cases root : (terminal retained).data.layers.IsRootLine line
  · exact assembleMoleculeConfiguration_root_apply Identity.equivFin _ _ ⟨line, root⟩
  · exact assembleMoleculeConfiguration_nonroot_apply Identity.equivFin _ _ ⟨line, root⟩

private theorem terminal_scale (left : ℝ)
    (density : Configuration d (terminal retained).data.incidence.lineCount → ℝ)
    (output : Configuration d (terminal retained).data.incidence.lineCount) :
    geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        (fun initial => left * density initial) output =
      left * geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        density output := by
  unfold geometricUnsignedOperator
  rw [← tsum_mul_left]
  apply tsum_congr
  intro initial
  by_cases member : initial.1 ∈ geometricReductionSupport (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
  · simp only [Set.indicator_of_mem member]
  · simp only [Set.indicator_of_notMem member, mul_zero]

private theorem kernel_eq_topPrefix
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    fullErrorSourceGeometricHistoryKernel two retained previous included choice full hd positive tau fA boundary
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
      associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
        epsilonPrefix (d := d) two previous choice epsilon (ell.1 - 1) *
        pieceUnsignedOperator (fullErrorSourceSequence two retained previous included choice)
          (equation587TerminalPositiveLayer ell)
          (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
            (fullErrorSourceSequence_isFull two retained previous included choice full)
            (equation587TerminalPositiveLayer ell))
          Identity.equivFin Identity.equivFin hd positive tau
          (actualPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl) z := by
  let priorOp := actualPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl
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
    change scale * actualPrefix two retained previous included choice full hd positive tau fA boundary
      (ell.1 - 1) le_rfl (topInsert two retained previous included choice initial z) = density initial
    rw [actualPrefix_read]
    have prefixRead := prefix_read two retained previous included choice full hd positive tau fA boundary
      (ell.1 - 1) le_rfl (topInsert two retained previous included choice initial z)
    have remaining : futureFactor two retained previous included choice tau fA (ell.1 - 1)
        (topInsert two retained previous included choice initial z) = 1 :=
      Finset.prod_eq_one (fun piece _ => ite_eq_right (not_lt.mpr (Finset.mem_Icc.mp piece.2).2))
    rw [remaining, mul_one, historyRead_topInsert, rootRead_topInsert] at prefixRead
    change scale * (_ * topBirth two retained previous included choice tau fA
      (topInsert two retained previous included choice initial z)) = _
    rw [← mul_assoc, prefixRead, topBirth_insert]
    change priorKernel initial * _ = _ * priorKernel initial
    exact mul_comm _ _
  have topRead := piece_read two retained previous included choice full hd positive tau
    (equation587TerminalPositiveLayer ell) (top_piece two retained previous included choice)
    (fullErrorRetainedRepresentative_conditions retained).2 priorOp z
  change pieceUnsignedOperator _ _ _ _ _ _ _ _ priorOp z =
    geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
      (fun initial => priorOp (topInsert two retained previous included choice initial z))
      (topProject two retained previous included choice z) at topRead
  have scaled : scale * geometricUnsignedOperator (fullErrorRetainedDeletion retained)
      Identity.equivFin hd positive tau
      (fun initial => priorOp (topInsert two retained previous included choice initial z))
      (topProject two retained previous included choice z) =
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
        density (topProject two retained previous included choice z) :=
    (terminal_scale retained hd positive tau scale
      (fun initial => priorOp (topInsert two retained previous included choice initial z))
      (topProject two retained previous included choice z)).symm.trans
      (congrArg (fun input => geometricUnsignedOperator (fullErrorRetainedDeletion retained)
        Identity.equivFin hd positive tau input (topProject two retained previous included choice z))
        (funext inputRead))
  have kernelRead :
      fullErrorSourceGeometricHistoryKernel two retained previous included choice full hd positive tau fA boundary
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
      associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
        geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau
          density (topProject two retained previous included choice z) := by
    change associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau density
        (assembleMoleculeConfiguration Identity.equivFin
          ((fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1,
            (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.1)) = _
    exact congrArg (fun output => associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
      geometricUnsignedOperator (fullErrorRetainedDeletion retained) Identity.equivFin hd positive tau density output)
      (top_assemble two retained previous included choice full hd positive tau fA boundary z)
  refine kernelRead.trans ((congrArg
    (fun value => associatedIntegralEpsilonFactor d (terminal retained).data epsilon * value) scaled.symm).trans ?_)
  rw [← topRead]
  exact (mul_assoc _ _ _).symm


private theorem product_eq_topPrefix :
    Section5GeometricOperatorProduct.operatorProduct
        (fullErrorSourceSequence two retained previous included choice)
        (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
          (fullErrorSourceSequence_isFull two retained previous included choice full))
        Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
        (sourceInputOnWhole two retained previous included choice (epsilon := epsilon) tau fA boundary) =
      pieceUnsignedOperator (fullErrorSourceSequence two retained previous included choice)
        (equation587TerminalPositiveLayer ell)
        (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
          (fullErrorSourceSequence_isFull two retained previous included choice full)
          (equation587TerminalPositiveLayer ell))
        Identity.equivFin Identity.equivFin hd positive tau
        (actualPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl) := by
  let S := fullErrorSourceSequence two retained previous included choice
  let op := fun piece : PositiveCumulantLayerIndex ell.1 =>
    pieceUnsignedOperator S piece
      (section5FullSourcePieceDeletion S
        (fullErrorSourceSequence_isFull two retained previous included choice full) piece)
      Identity.equivFin Identity.equivFin hd positive tau
  let entry : Fin ell.1 → PositiveCumulantLayerIndex ell.1 := fun index =>
    ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  change (List.ofFn (fun index : Fin ell.1 => op (entry index))).foldl
      (fun density operator => operator density)
      (sourceInputOnWhole two retained previous included choice (epsilon := epsilon) tau fA boundary) =
    op (equation587TerminalPositiveLayer ell)
      (actualPrefix two retained previous included choice full hd positive tau fA boundary (ell.1 - 1) le_rfl)
  rw [ofFn_prefix_last (by omega), List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have lastIndex : entry ⟨ell.1 - 1, by omega⟩ = equation587TerminalPositiveLayer ell := by
    apply Subtype.ext
    change ell.1 - 1 + 1 = ell.1
    omega
  rw [lastIndex, actualPrefix_fold]
  rfl

private theorem epsilon_product :
    (∏ piece : PositiveCumulantLayerIndex ell.1,
      associatedIntegralEpsilonFactor d
        ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.data epsilon) =
      associatedIntegralEpsilonFactor d (terminal retained).data epsilon *
        epsilonPrefix (d := d) two previous choice epsilon (ell.1 - 1) := by
  rw [← (piecesWithTerminal (n := ell.1) (Finset.mem_Icc.mp ell.2).1).prod_comp]
  rw [Fintype.prod_option]
  change associatedIntegralEpsilonFactor d
      ((fullErrorSourceSequence two retained previous included choice).pieces
        (equation587TerminalPositiveLayer ell)).1.data epsilon * _ = _
  rw [top_piece]
  congr 1
  apply Finset.prod_congr rfl
  intro piece _
  rw [ite_eq_left (Finset.mem_Icc.mp piece.2).2]
  exact congrArg (fun M : LabeledMolecule => associatedIntegralEpsilonFactor d M.data epsilon)
    (lower_piece two retained previous included choice piece)

private theorem kernel_eq_product
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    fullErrorSourceGeometricHistoryKernel two retained previous included choice full hd positive tau fA boundary
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonFactor d
          ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.data epsilon) *
        Section5GeometricOperatorProduct.operatorProduct
          (fullErrorSourceSequence two retained previous included choice)
          (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
            (fullErrorSourceSequence_isFull two retained previous included choice full))
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (sourceInputOnWhole two retained previous included choice (epsilon := epsilon) tau fA boundary) z := by
  rw [epsilon_product, product_eq_topPrefix]
  exact kernel_eq_topPrefix two retained previous included choice full hd positive tau fA boundary z


private theorem zero_roots :
    (fullErrorSourceSequence two retained previous included choice).roots (equation588ZeroRootIndex ell) =
      (prior two previous choice).roots (equation588ZeroRootIndex (previousLayer two)) :=
  lower_root two retained previous included choice (equation588ZeroRootIndex (previousLayer two))

private theorem first_piece :
    ((fullErrorSourceSequence two retained previous included choice).pieces (equation588FirstPositiveLayer ell)).1 =
      ((prior two previous choice).pieces (equation588FirstPositiveLayer (previousLayer two))).1 :=
  lower_piece two retained previous included choice (equation588FirstPositiveLayer (previousLayer two))

private def transportForest {A B : Finset ℕ} (same : A = B) (F : Equation571InitialForestSummand B) :
    Equation571InitialForestSummand A := same.symm ▸ F

private def transportForestEdges {A B : Finset ℕ} (same : A = B) (F : Equation571InitialForestSummand B) :
    (transportForest same F).Edge ≃ F.Edge := by
  subst B
  exact Equiv.refl _

private theorem transportForest_realizes {A B : Finset ℕ} (same : A = B)
    (F : Equation571InitialForestSummand B) (M : LabeledMolecule) (realizes : F.Realizes M) :
    (transportForest same F).Realizes M := by
  subst B
  exact realizes

/-- The SAME original initial forest, transported only along the proved
identity of the appended and original layer-zero root sets. -/
def fullErrorSourceInitialForest : Equation571InitialForestSummand
    ((fullErrorSourceSequence two retained previous included choice).roots (equation588ZeroRootIndex ell)) :=
  transportForest (zero_roots two retained previous included choice)
    (forest (ell := previousLayer two) (normalizedSections parameters) choice)

/-- The transported original forest realizes the actual appended first piece. -/
theorem fullErrorSourceInitialForest_realizes :
    (fullErrorSourceInitialForest two retained previous included choice).Realizes
      ((fullErrorSourceSequence two retained previous included choice).pieces (equation588FirstPositiveLayer ell)).1 := by
  rw [first_piece]
  exact transportForest_realizes (zero_roots two retained previous included choice)
    (forest (ell := previousLayer two) (normalizedSections parameters) choice) _
    (forest_realizes (ell := previousLayer two) (normalizedSections parameters) choice)

/-- Original forest-edge boundary choices on the actual appended first links. -/
def fullErrorSourceInitialBoundary :
    ((fullErrorSourceSequence two retained previous included choice).pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.Link → InitialLinkBoundaryConvention :=
  fun link => boundary (transportForestEdges (zero_roots two retained previous included choice)
    (forest (ell := previousLayer two) (normalizedSections parameters) choice)
    (((fullErrorSourceInitialForest two retained previous included choice).linkEquivOfRealizes
      ((fullErrorSourceSequence two retained previous included choice).pieces (equation588FirstPositiveLayer ell)).1
      (fullErrorSourceInitialForest_realizes two retained previous included choice)).symm link))

private def initialRootRead
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    LabelConfiguration d ((fullErrorSourceSequence two retained previous included choice).roots
      (equation588ZeroRootIndex ell)) :=
  fun label => z (Section15StructuralEngine.equation588PieceLineToCandidateRaw
    (fullErrorSourceSequence two retained previous included choice) (equation588FirstPositiveLayer ell)
    ((((fullErrorSourceSequence two retained previous included choice).pieces
      (equation588FirstPositiveLayer ell)).1.labels.linesLabeledByEquiv
      ((fullErrorSourceSequence two retained previous included choice).roots (equation588ZeroRootIndex ell))
      (by rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
          exact (fullErrorSourceSequence two retained previous included choice).previousRoot_subset_labelSet _)).symm label).1).val

private def initialNames :
    {label : ℕ // label ∈ (fullErrorSourceSequence two retained previous included choice).roots
      (equation588ZeroRootIndex ell)} ≃
      {label : ℕ // label ∈ (prior two previous choice).roots
        (equation588ZeroRootIndex (previousLayer two))} :=
  Equiv.subtypeEquivRight (fun _ => by rw [zero_roots])

private theorem initialRootRead_original
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    (fun label => initialRootRead two retained previous included choice z
      ((initialNames two retained previous included choice).symm label)) =
        rootRead two retained previous included choice 0 (Nat.zero_le _) z := by
  funext label
  let S := fullErrorSourceSequence two retained previous included choice
  let first := equation588FirstPositiveLayer ell
  let oldFirst := equation588FirstPositiveLayer (previousLayer two)
  let oldLine := definition514MarkedLineOfPreviousLabel (lowerMarked two previous choice oldFirst) label
  let sourceLine := ((S.pieces first).1.labels.linesLabeledByEquiv
    (S.roots (equation588ZeroRootIndex ell)) (by
      rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
      exact S.previousRoot_subset_labelSet _)).symm
        ((initialNames two retained previous included choice).symm label)
  have same : sourceLine.1 = (lowerIso two retained previous included choice oldFirst).incidenceIso.lineEquiv oldLine := by
    apply (S.pieces first).1.labels.injective
    have named := (S.pieces first).1.labels.linesLabeledByEquiv_symm_label
      (S.roots (equation588ZeroRootIndex ell)) (by
        rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
        exact S.previousRoot_subset_labelSet _) ((initialNames two retained previous included choice).symm label)
    have oldNamed := definition514MarkedLineOfPreviousLabel_label (lowerMarked two previous choice oldFirst) label
    change (S.pieces first).1.labels sourceLine.1 = _ at named
    exact named.trans (oldNamed.symm.trans
      (lowerIso_labels two retained previous included choice oldFirst oldLine).symm)
  change z (Section15StructuralEngine.equation588PieceLineToCandidateRaw S first sourceLine.1).val = _
  rw [same]
  rfl

private theorem initialForestInput_transport {A B : Finset ℕ} (same : A = B)
    (F : Equation571InitialForestSummand B)
    (choices : F.Edge → InitialLinkBoundaryConvention) (root : LabelConfiguration d A) :
    initialForestInput (transportForest same F) epsilon fA
        (fun edge => choices (transportForestEdges same F edge)) root =
      initialForestInput F epsilon fA choices
        (fun label => root ((Equiv.subtypeEquivRight (fun label => by rw [same])).symm label)) := by
  subst B
  rfl

private def allBirth (z : Configuration d (whole two retained previous included choice).incidence.lineCount) : ℝ :=
  ∏ piece : PositiveCumulantLayerIndex ell.1,
    ∏ line : {line : ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.data.incidence.Line //
      ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.labels line ∉
        (fullErrorSourceSequence two retained previous included choice).roots (equation587PreviousRootIndex piece)},
      |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw (fullErrorSourceSequence two retained previous included choice)
          piece line.1).val)|

private theorem birth_eq_of_eq (piece : PositiveCumulantLayerIndex ell.1) {M : LabeledMolecule}
    (same : ((fullErrorSourceSequence two retained previous included choice).pieces piece).1 = M)
    {Q : Finset ℕ}
    (previousSame : (fullErrorSourceSequence two retained previous included choice).roots
      (equation587PreviousRootIndex piece) = Q)
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    (∏ line : {line : ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.data.incidence.Line //
      ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.labels line ∉
        (fullErrorSourceSequence two retained previous included choice).roots (equation587PreviousRootIndex piece)},
      |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw (fullErrorSourceSequence two retained previous included choice)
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
  rw [← (piecesWithTerminal (n := ell.1) (Finset.mem_Icc.mp ell.2).1).prod_comp, Fintype.prod_option]
  have top := birth_eq_of_eq two retained previous included choice tau fA
    (equation587TerminalPositiveLayer ell) (top_piece two retained previous included choice)
    (top_previous two retained previous included choice) z
  change _ = topBirth two retained previous included choice tau fA z at top
  have lower :
      (∏ piece : PositiveCumulantLayerIndex (ell.1 - 1),
        ∏ line : {line : ((fullErrorSourceSequence two retained previous included choice).pieces
            (includePiece piece)).1.data.incidence.Line //
          ((fullErrorSourceSequence two retained previous included choice).pieces (includePiece piece)).1.labels line ∉
            (fullErrorSourceSequence two retained previous included choice).roots (equation587PreviousRootIndex (includePiece piece))},
          |fA (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (z (Section15StructuralEngine.equation588PieceLineToCandidateRaw (fullErrorSourceSequence two retained previous included choice)
              (includePiece piece) line.1).val)|) =
        futureFactor two retained previous included choice tau fA 0 z := by
    apply Finset.prod_congr rfl
    intro piece _
    rw [ite_eq_left (by have low := (Finset.mem_Icc.mp piece.2).1; omega)]
    exact birth_eq_of_eq two retained previous included choice tau fA (includePiece piece)
      (lower_piece two retained previous included choice piece)
      (lower_root two retained previous included choice (equation587PreviousRootIndex piece)) z
  exact (congrArg₂ (fun left right : ℝ => left * right) top lower).trans (mul_comm _ _)

private theorem literalInput_initialForest
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    sourcePieceLiteralForestBirthInput (fullErrorSourceSequence two retained previous included choice)
        (fullErrorSourceInitialForest two retained previous included choice)
        (fullErrorSourceInitialForest_realizes two retained previous included choice)
        Identity.equivFin tau epsilon fA
        (fullErrorSourceInitialBoundary two retained previous included choice boundary) z =
      initialForestInput (fullErrorSourceInitialForest two retained previous included choice) epsilon fA
        (fun edge => boundary (transportForestEdges (zero_roots two retained previous included choice)
          (forest (ell := previousLayer two) (normalizedSections parameters) choice) edge))
        (initialRootRead two retained previous included choice z) *
        allBirth two retained previous included choice tau fA z := by
  let S := fullErrorSourceSequence two retained previous included choice
  let F := fullErrorSourceInitialForest two retained previous included choice
  let realizes := fullErrorSourceInitialForest_realizes two retained previous included choice
  let first := equation588FirstPositiveLayer ell
  have vertex (label : {label : ℕ // label ∈ S.roots (equation588ZeroRootIndex ell)}) :
      (F.vertexEmbeddingOfRealizes (S.pieces first).1 realizes
        (Section15StructuralEngine.equation588Piece_singleLayerAt S first).1 label).1 =
      (((S.pieces first).1.labels.linesLabeledByEquiv (S.roots (equation588ZeroRootIndex ell)) (by
        rw [← equation588PreviousRootIndex_first_eq_zeroRootIndex ell]
        exact S.previousRoot_subset_labelSet _)).symm label).1 := by
    apply (S.pieces first).1.labels.injective
    exact (F.vertexEmbeddingOfRealizes_label (S.pieces first).1 realizes
      (Section15StructuralEngine.equation588Piece_singleLayerAt S first).1 label).trans
      ((S.pieces first).1.labels.linesLabeledByEquiv_symm_label _ _ label).symm
  have forestRead :
      (fun label => z (Identity.equivFin (Section15StructuralEngine.equation588FirstPieceLineToCandidateRaw S
        (F.vertexEmbeddingOfRealizes (S.pieces first).1 realizes
          (Section15StructuralEngine.equation588Piece_singleLayerAt S first).1 label).1))) =
      initialRootRead two retained previous included choice z := by
    funext label
    change z (Section15StructuralEngine.equation588PieceLineToCandidateRaw S first _).val = _
    rw [vertex]
    rfl
  have boundaryRead (edge : F.Edge) :
      fullErrorSourceInitialBoundary two retained previous included choice boundary
          (F.linkEquivOfRealizes (S.pieces first).1 realizes edge) =
        boundary (transportForestEdges (zero_roots two retained previous included choice)
          (forest (ell := previousLayer two) (normalizedSections parameters) choice) edge) := by
    exact congrArg (fun edge => boundary (transportForestEdges (zero_roots two retained previous included choice)
      (forest (ell := previousLayer two) (normalizedSections parameters) choice) edge))
      ((F.linkEquivOfRealizes (S.pieces first).1 realizes).symm_apply_apply edge)
  let forestTerm : ℝ := ∏ edge : F.Edge,
    initialLinkDistanceFactor (boundary (transportForestEdges (zero_roots two retained previous included choice)
      (forest (ell := previousLayer two) (normalizedSections parameters) choice) edge)) d epsilon
      (Section5Equation588.literalInitialForestDistance (initialRootRead two retained previous included choice z) edge.1)
  let forestRaw : ℝ := ∏ edge : F.Edge,
    initialLinkDistanceFactor (fullErrorSourceInitialBoundary two retained previous included choice boundary
      (F.linkEquivOfRealizes (S.pieces first).1 realizes edge)) d epsilon
      (Section5Equation588.literalInitialForestDistance (initialRootRead two retained previous included choice z) edge.1)
  let initialTerm : ℝ := ∏ label : {label : ℕ // label ∈ S.roots (equation588ZeroRootIndex ell)},
    |fA 0 (initialRootRead two retained previous included choice z label)|
  have boundaryProduct : forestRaw = forestTerm := by
    apply Finset.prod_congr rfl
    intro edge _
    exact congrArg (fun kind => initialLinkDistanceFactor kind d epsilon
      (Section5Equation588.literalInitialForestDistance (initialRootRead two retained previous included choice z) edge.1))
      (boundaryRead edge)
  unfold sourcePieceLiteralForestBirthInput
  dsimp only
  erw [forestRead]
  change forestRaw * (allBirth two retained previous included choice tau fA z * initialTerm) =
    (initialTerm * forestTerm) * allBirth two retained previous included choice tau fA z
  rw [boundaryProduct]
  ring

private theorem sourceInput_eq_literal :
    sourceInputOnWhole two retained previous included choice (epsilon := epsilon) tau fA boundary =
      sourcePieceLiteralForestBirthInput (fullErrorSourceSequence two retained previous included choice)
        (fullErrorSourceInitialForest two retained previous included choice)
        (fullErrorSourceInitialForest_realizes two retained previous included choice)
        Identity.equivFin tau epsilon fA
        (fullErrorSourceInitialBoundary two retained previous included choice boundary) := by
  funext z
  rw [literalInput_initialForest, allBirth_original]
  have transported := initialForestInput_transport (d := d) (epsilon := epsilon) fA
    (zero_roots two retained previous included choice)
    (forest (ell := previousLayer two) (normalizedSections parameters) choice) boundary
    (initialRootRead two retained previous included choice z)
  have originalRead :
      initialForestInput (fullErrorSourceInitialForest two retained previous included choice) epsilon fA
        (fun edge => boundary (transportForestEdges (zero_roots two retained previous included choice)
          (forest (ell := previousLayer two) (normalizedSections parameters) choice) edge))
        (initialRootRead two retained previous included choice z) =
      initialForestInput (forest (ell := previousLayer two) (normalizedSections parameters) choice)
        epsilon fA boundary (rootRead two retained previous included choice 0 (Nat.zero_le _) z) :=
    transported.trans (congrArg
      (initialForestInput (forest (ell := previousLayer two) (normalizedSections parameters) choice) epsilon fA boundary)
      (initialRootRead_original two retained previous included choice z))
  rw [originalRead]
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc _ _ _

/-- The original joint exceptional history equals the ordered structural
operator product on the SAME appended whole, with every original forest,
birth-density and epsilon factor retained. This is a pointwise readback;
no integration, regularity of the terminal, or target weight identity is assumed. -/
theorem fullErrorSource_geometricHistory_eq_operatorProduct
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    fullErrorSourceGeometricHistoryKernel two retained previous included choice full hd positive tau fA boundary
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).1
        (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2 =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        associatedIntegralEpsilonFactor d
          ((fullErrorSourceSequence two retained previous included choice).pieces piece).1.data epsilon) *
        Section5GeometricOperatorProduct.operatorProduct
          (fullErrorSourceSequence two retained previous included choice)
          (section5FullSourcePieceDeletion (fullErrorSourceSequence two retained previous included choice)
            (fullErrorSourceSequence_isFull two retained previous included choice full))
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (sourcePieceLiteralForestBirthInput (fullErrorSourceSequence two retained previous included choice)
            (fullErrorSourceInitialForest two retained previous included choice)
            (fullErrorSourceInitialForest_realizes two retained previous included choice)
            Identity.equivFin tau epsilon fA
            (fullErrorSourceInitialBoundary two retained previous included choice boundary)) z := by
  rw [← sourceInput_eq_literal]
  exact kernel_eq_product two retained previous included choice full hd positive tau fA boundary z


/-- The unique exceptional terminal and the original prefix layer indices. -/
def fullErrorSourcePieceIndexEquiv : Option (PositiveCumulantLayerIndex (ell.1 - 1)) ≃
    PositiveCumulantLayerIndex ell.1 :=
  piecesWithTerminal (n := ell.1) (Finset.mem_Icc.mp ell.2).1

/-- Native lower pieces are the SAME original selected molecules. -/
theorem fullErrorSourceLowerPiece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((fullErrorSourceSequence two retained previous included choice).pieces
      (fullErrorSourcePieceIndexEquiv (ell := ell) (some piece))).1 =
        ((prior two previous choice).pieces piece).1 :=
  lower_piece two retained previous included choice piece

/-- The terminal piece is the SAME original full error representative. -/
theorem fullErrorSourceTerminalPiece :
    ((fullErrorSourceSequence two retained previous included choice).pieces
      (fullErrorSourcePieceIndexEquiv (ell := ell) none)).1 = terminal retained :=
  top_piece two retained previous included choice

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

/-- Read the appended history through the already proved original
piece-to-history volume chart. No second history chart is constructed. -/
theorem fullErrorSourceHistoryCoordinates_history_read
    (z : Configuration d (whole two retained previous included choice).incidence.lineCount) :
    (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.2 =
      Section5FullSourceGeometricHistoryIntegral.fullSourcePiecesToHistory (ell := previousLayer two)
        choice full (previous_positive retained previous included) hd positive tau fA boundary
        (fun piece line => z (lowerRaw two retained previous included choice piece line.1).val) := by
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
  change (fullErrorSourceHistoryCoordinates two retained previous included choice full hd positive tau fA boundary z).2.2 =
    (fullSourceHistoryCoordinates (ell := previousLayer two) choice full
      (previous_positive retained previous included) hd positive tau fA boundary old).2 at original
  rw [original, Section5FullSourceGeometricHistoryIntegral.fullSourcePiecesToHistory_read]
  congr 1
  funext piece line
  exact same piece line

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5FullErrorSourceGeometricProduct
