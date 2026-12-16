module

public import Boltzmann.HardSphere.Section5InitialGainErrorSource
public import Boltzmann.HardSphere.Section5GeometricOperatorReadback
public import Boltzmann.HardSphere.Section5StructuralSpliceInputDensity

/-!
# Actual coordinate incidences for the corrected exceptional append

These are the existing structural line and lifespan readers specialized
only to the actual corrected prefix plus the original exceptional top.
They supply the finite history/product reader without changing the flow,
the lower source, or any initial gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryRaw
open Classical Boltzmann.Molecule
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainErrorSource
open Section15StructuralEngine Section5SpliceDensity
open Section5ExceptionalTerminalPrefixFaithfulness
open Section5GeometricOperatorReadback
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
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData
  (errorSourceSequence two retained previous included choice)

def includePiece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩

theorem lower_piece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((errorSourceSequence two retained previous included choice).pieces
      (includePiece (ell := ell) piece)).1 = ((prior two previous choice).pieces piece).1 :=
  appendErrorTerminalOfSequence_lower two (terminal retained)
    (fullErrorRetainedRepresentative_conditions retained).1.1 included (prior two previous choice) piece

theorem top_piece :
    ((errorSourceSequence two retained previous included choice).pieces
      (equation587TerminalPositiveLayer ell)).1 = terminal retained :=
  errorSourceSequence_top two retained previous included choice

theorem lower_root (index : CumulantLayerIndex (ell.1 - 1)) :
    (errorSourceSequence two retained previous included choice).roots
      ⟨index.1, Finset.mem_Icc.mpr
        ⟨Nat.zero_le _, (Finset.mem_Icc.mp index.2).2.trans (Nat.sub_le _ _)⟩⟩ =
      (prior two previous choice).roots index :=
  errorSourceSequence_roots two retained previous included choice _ (Finset.mem_Icc.mp index.2).2

theorem top_previous :
    (errorSourceSequence two retained previous included choice).roots
      (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) = previous := by
  rw [errorSourceSequence_roots two retained previous included choice _ (by exact le_rfl)]
  exact (prior two previous choice).terminalRoot_eq

def equalIso {first second : LabeledMolecule} (same : first = second) :
    MoleculeDataIso first.data second.data := by
  subst second
  exact MoleculeDataIso.refl first.data

theorem equalIso_labels {first second : LabeledMolecule} (same : first = second)
    (line : first.data.incidence.Line) :
    second.labels ((equalIso same).incidenceIso.lineEquiv line) = first.labels line := by
  subst second
  rfl

def lowerIso (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :=
  equalIso (lower_piece two retained previous included choice piece).symm

def topIso := equalIso (top_piece two retained previous included choice).symm

theorem lowerIso_labels (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : ((prior two previous choice).pieces piece).1.data.incidence.Line) :
    ((errorSourceSequence two retained previous included choice).pieces (includePiece piece)).1.labels
      ((lowerIso two retained previous included choice piece).incidenceIso.lineEquiv line) =
        ((prior two previous choice).pieces piece).1.labels line :=
  equalIso_labels (lower_piece two retained previous included choice piece).symm line

theorem topIso_labels (line : (terminal retained).data.incidence.Line) :
    ((errorSourceSequence two retained previous included choice).pieces (equation587TerminalPositiveLayer ell)).1.labels
      ((topIso two retained previous included choice).incidenceIso.lineEquiv line) =
        (terminal retained).labels line :=
  equalIso_labels (top_piece two retained previous included choice).symm line

def lowerRaw (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : ((prior two previous choice).pieces piece).1.data.incidence.Line) :
    (whole two retained previous included choice).incidence.Line :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (errorSourceSequence two retained previous included choice)
    (includePiece piece) ((lowerIso two retained previous included choice piece).incidenceIso.lineEquiv line)

def topRaw (line : (terminal retained).data.incidence.Line) :
    (whole two retained previous included choice).incidence.Line :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (errorSourceSequence two retained previous included choice)
    (equation587TerminalPositiveLayer ell) ((topIso two retained previous included choice).incidenceIso.lineEquiv line)

def lowerEmbedding (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    Fin ((prior two previous choice).pieces piece).1.data.incidence.lineCount ↪
      Fin (whole two retained previous included choice).incidence.lineCount :=
  ⟨fun particle => (lowerRaw two retained previous included choice piece ⟨particle⟩).val, by
    intro first second equal
    have rawEqual : lowerRaw two retained previous included choice piece ⟨first⟩ =
        lowerRaw two retained previous included choice piece ⟨second⟩ := Identity.equivFin.injective equal
    have lineEqual := (Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective
      (errorSourceSequence two retained previous included choice) (includePiece piece)) rawEqual
    exact congrArg (fun line => line.val)
      ((lowerIso two retained previous included choice piece).incidenceIso.lineEquiv.injective lineEqual)⟩

def topEmbedding : Fin (terminal retained).data.incidence.lineCount ↪
    Fin (whole two retained previous included choice).incidence.lineCount :=
  ⟨fun particle => (topRaw two retained previous included choice ⟨particle⟩).val, by
    intro first second equal
    have rawEqual : topRaw two retained previous included choice ⟨first⟩ =
        topRaw two retained previous included choice ⟨second⟩ := Identity.equivFin.injective equal
    have lineEqual := (Section15StructuralEngine.equation588PieceLineToCandidateRaw_injective
      (errorSourceSequence two retained previous included choice)
      (equation587TerminalPositiveLayer ell)) rawEqual
    exact congrArg (fun line => line.val)
      ((topIso two retained previous included choice).incidenceIso.lineEquiv.injective lineEqual)⟩


theorem lower_raw_interface
    (current next : PositiveCumulantLayerIndex (ell.1 - 1))
    (adjacent : current.1 + 1 = next.1)
    (root : RootLine ((prior two previous choice).pieces current).1.data.layers) :
    lowerRaw two retained previous included choice current root.1 =
      lowerRaw two retained previous included choice next
        ((prior two previous choice).interfaceLineEquiv current next adjacent root).1 := by
  let S := errorSourceSequence two retained previous included choice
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

theorem lower_nonroot_absent
    (earlier later : PositiveCumulantLayerIndex (ell.1 - 1)) (ordered : earlier.1 < later.1)
    (line : NonrootLine ((prior two previous choice).pieces earlier).1.data.layers) :
    (lowerRaw two retained previous included choice earlier line.1).val ∉
      Set.range (lowerEmbedding two retained previous included choice later) := by
  rintro ⟨particle, named⟩
  have same : lowerRaw two retained previous included choice later ⟨particle⟩ =
      lowerRaw two retained previous included choice earlier line.1 := Identity.equivFin.injective named
  let S := errorSourceSequence two retained previous included choice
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

theorem lower_birth_absent
    (current later : PositiveCumulantLayerIndex (ell.1 - 1)) (ordered : current.1 < later.1)
    (line : ((prior two previous choice).pieces later).1.data.incidence.Line)
    (born : ((prior two previous choice).pieces later).1.labels line ∉
      (prior two previous choice).roots (equation587PreviousRootIndex later)) :
    (lowerRaw two retained previous included choice later line).val ∉
      Set.range (lowerEmbedding two retained previous included choice current) := by
  rintro ⟨particle, named⟩
  have same : lowerRaw two retained previous included choice current ⟨particle⟩ =
      lowerRaw two retained previous included choice later line := Identity.equivFin.injective named
  let S := errorSourceSequence two retained previous included choice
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



theorem top_nonroot_absent
    (earlier : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : NonrootLine ((prior two previous choice).pieces earlier).1.data.layers) :
    (lowerRaw two retained previous included choice earlier line.1).val ∉
      Set.range (topEmbedding two retained previous included choice) := by
  rintro ⟨particle, named⟩
  have same : topRaw two retained previous included choice ⟨particle⟩ =
      lowerRaw two retained previous included choice earlier line.1 := Identity.equivFin.injective named
  let S := errorSourceSequence two retained previous included choice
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


theorem top_birth_absent
    (current : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : (terminal retained).data.incidence.Line) (born : (terminal retained).labels line ∉ previous) :
    (topRaw two retained previous included choice line).val ∉
      Set.range (lowerEmbedding two retained previous included choice current) := by
  rintro ⟨particle, named⟩
  have same : lowerRaw two retained previous included choice current ⟨particle⟩ =
      topRaw two retained previous included choice line := Identity.equivFin.injective named
  let S := errorSourceSequence two retained previous included choice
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

/-- The original prefix's last root lines carry precisely the literal
previous-label set selected at the unchanged exceptional terminal. -/
def prefixTerminalRootNames :
    RootLine ((prior two previous choice).pieces
      (equation587TerminalPositiveLayer (previousLayer two))).1.data.layers ≃
      {label : ℕ // label ∈ previous} :=
  (LineLabeling.rootLineEquivRootLabelSet ((prior two previous choice).pieces
    (equation587TerminalPositiveLayer (previousLayer two))).1).trans
    (Equiv.subtypeEquivRight (fun label => by
      rw [(prior two previous choice).piece_rootLabelSet_eq]
      change label ∈ (prior two previous choice).roots
        (equation587TerminalRootIndex (previousLayer two)) ↔ label ∈ previous
      rw [(prior two previous choice).terminalRoot_eq]))

/-- The actual adjacent splice at the exceptional interface, with no
identification by unrelated equal labels. -/
theorem top_previous_raw
    (root : RootLine ((prior two previous choice).pieces
      (equation587TerminalPositiveLayer (previousLayer two))).1.data.layers) :
    lowerRaw two retained previous included choice
        (equation587TerminalPositiveLayer (previousLayer two)) root.1 =
      topRaw two retained previous included choice
        (((terminal retained).labels.linesLabeledByEquiv previous included).symm
          (prefixTerminalRootNames two previous choice root)).1 := by
  let S := errorSourceSequence two retained previous included choice
  let current := includePiece (ell := ell) (equation587TerminalPositiveLayer (previousLayer two))
  let top := equation587TerminalPositiveLayer ell
  have adjacent : current.1 + 1 = top.1 := by
    dsimp [current, top, includePiece, previousLayer]
    omega
  let named := (lowerIso two retained previous included choice
    (equation587TerminalPositiveLayer (previousLayer two))).rootLineEquiv root
  let target := (((terminal retained).labels.linesLabeledByEquiv previous included).symm
    (prefixTerminalRootNames two previous choice root)).1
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

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryRaw
