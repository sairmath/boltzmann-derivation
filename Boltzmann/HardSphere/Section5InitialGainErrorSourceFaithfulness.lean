module

public import Boltzmann.HardSphere.Section5InitialGainErrorSource
public import Boltzmann.HardSphere.Section5InitialGainSourceFaithfulness
public import Boltzmann.HardSphere.Section5ExceptionalTerminalSourceRecovery

/-!
# The complete corrected prefix at a fixed original error terminal

The existing full native cuts recover the actual piece maps, their owner
equations, the interfaces and the preceding literal root set. Restrict those
maps to the same chosen regular prefix. Whole gain transport then reflects
through the actual first-piece bottom-end embedding and recovers the full
zero-layer support before corrected source faithfulness is applied.
The original error terminal is fixed throughout; no outer class or orbit
coordinate is identified here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorSourceFaithfulness

open Classical Boltzmann.Molecule
open Section5InitialGainRecursiveSource Section5InitialGainSourceFaithfulness
open Section5FullSourcePaperHistory (normalizedSections)
open Section15StructuralEngine Section5ExceptionalTerminalPrefixFaithfulness
open Section5InitialGainErrorSource

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))

private def prefixLayer : PositiveCumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.sub_le _ _).trans (Finset.mem_Icc.mp ell.2).2⟩⟩

private def includePiece (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    PositiveCumulantLayerIndex ell.1 :=
  ⟨piece.1, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp piece.2).1, (Finset.mem_Icc.mp piece.2).2.trans (Nat.sub_le _ _)⟩⟩

private abbrev priorSequence (previous : Finset ℕ)
    (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous) :=
  sequence (ell := prefixLayer two) (normalizedSections parameters) choice

private theorem lower_piece {previous : Finset ℕ}
    (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)
    (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    ((errorSourceSequence two retained previous included choice).pieces (includePiece piece)).1 =
      ((priorSequence two previous choice).pieces piece).1 :=
  appendErrorTerminalOfSequence_lower two (fullErrorRetainedOneLayer retained).molecule
    (fullErrorRetainedRepresentative_conditions retained).1.1 included
    (priorSequence two previous choice) piece

private def equalPieceIso {source target : LabeledMolecule} (same : source = target) :
    MoleculeDataIso source.data target.data := by
  subst target
  exact MoleculeDataIso.refl source.data

private theorem equalPieceIso_labels {source target : LabeledMolecule} (same : source = target)
    (line : source.data.incidence.Line) :
    target.labels ((equalPieceIso same).incidenceIso.lineEquiv line) = source.labels line := by
  subst target
  rfl

private def pieceReader {previous : Finset ℕ}
    (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)
    (piece : PositiveCumulantLayerIndex (ell.1 - 1)) :
    MoleculeDataIso ((priorSequence two previous choice).pieces piece).1.data
      ((errorSourceSequence two retained previous included choice).pieces (includePiece piece)).1.data :=
  equalPieceIso (lower_piece two retained included choice piece).symm

private theorem pieceReader_labels {previous : Finset ℕ}
    (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)
    (piece : PositiveCumulantLayerIndex (ell.1 - 1))
    (line : ((priorSequence two previous choice).pieces piece).1.data.incidence.Line) :
    ((errorSourceSequence two retained previous included choice).pieces (includePiece piece)).1.labels
        ((pieceReader two retained included choice piece).incidenceIso.lineEquiv line) =
      ((priorSequence two previous choice).pieces piece).1.labels line :=
  equalPieceIso_labels _ line

private theorem pieceReader_interface {previous : Finset ℕ}
    (included : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
    (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)
    (current next : PositiveCumulantLayerIndex (ell.1 - 1)) (adjacent : current.1 + 1 = next.1)
    (root : RootLine ((priorSequence two previous choice).pieces current).1.data.layers) :
    (pieceReader two retained included choice next).incidenceIso.lineEquiv
      (((priorSequence two previous choice).interfaceLineEquiv current next adjacent root).1) =
    ((errorSourceSequence two retained previous included choice).interfaceLineEquiv
      (includePiece current) (includePiece next) adjacent
        ((pieceReader two retained included choice current).rootLineEquiv root)).1 := by
  apply ((errorSourceSequence two retained previous included choice).pieces (includePiece next)).1.labels.injective
  rw [pieceReader_labels, Equation587ExactRegularRepresentativeSequence.interfaceLineEquiv_label,
    Section15StructuralSequence.interfaceLineEquiv_label]
  exact (pieceReader_labels two retained included choice current root.1).symm

section SamePrevious

variable {previous : Finset ℕ}
  (firstIncluded secondIncluded : previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)
  (first second : SourceChoice (normalizedSections parameters) (ell.1 - 1) previous)

private abbrev source := errorSourceSequence two retained previous firstIncluded first
private abbrev target := errorSourceSequence two retained previous secondIncluded second

variable (pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
    MoleculeDataIso ((source two retained firstIncluded first).pieces piece).1.data
      ((target two retained secondIncluded second).pieces piece).1.data)
  (interfaces : ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (root : RootLine ((source two retained firstIncluded first).pieces current).1.data.layers),
    (pieceIso next).incidenceIso.lineEquiv
      (((source two retained firstIncluded first).interfaceLineEquiv current next adjacent root).1) =
    ((target two retained secondIncluded second).interfaceLineEquiv current next adjacent
      ((pieceIso current).rootLineEquiv root)).1)
  (terminalLabels : ∀ line : ((source two retained firstIncluded first).pieces
      (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
    ((target two retained secondIncluded second).pieces (equation587TerminalPositiveLayer ell)).1.labels
      ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
    ((source two retained firstIncluded first).pieces (equation587TerminalPositiveLayer ell)).1.labels line)

include interfaces terminalLabels in
private theorem prefix_coherent :
    ∃ _iso : Section5Equation588.CoherentIso (priorSequence two previous first) (priorSequence two previous second),
      ∀ (piece : PositiveCumulantLayerIndex (ell.1 - 1))
        (line : ((source two retained firstIncluded first).pieces (includePiece piece)).1.data.incidence.Line),
        ((target two retained secondIncluded second).pieces (includePiece piece)).1.labels
          ((pieceIso (includePiece piece)).incidenceIso.lineEquiv line) =
        ((source two retained firstIncluded first).pieces (includePiece piece)).1.labels line := by
  let sourceRead := pieceReader two retained firstIncluded first
  let targetRead := pieceReader two retained secondIncluded second
  let prefixIso := fun piece => (sourceRead piece).trans
    ((pieceIso (includePiece piece)).trans (targetRead piece).symm)
  have cancellation (piece : PositiveCumulantLayerIndex (ell.1 - 1))
      (line : ((priorSequence two previous first).pieces piece).1.data.incidence.Line) :
      (targetRead piece).incidenceIso.lineEquiv ((prefixIso piece).incidenceIso.lineEquiv line) =
        (pieceIso (includePiece piece)).incidenceIso.lineEquiv
          ((sourceRead piece).incidenceIso.lineEquiv line) :=
    (targetRead piece).incidenceIso.lineEquiv.apply_symm_apply _
  have cancellationRoot (piece : PositiveCumulantLayerIndex (ell.1 - 1))
      (root : RootLine ((priorSequence two previous first).pieces piece).1.data.layers) :
      (targetRead piece).rootLineEquiv ((prefixIso piece).rootLineEquiv root) =
        (pieceIso (includePiece piece)).rootLineEquiv ((sourceRead piece).rootLineEquiv root) :=
    Subtype.ext (cancellation piece root.1)
  have compatible : Equation588PiecewiseInterfaceCompatible
      (priorSequence two previous first) (priorSequence two previous second) prefixIso := by
    intro current next adjacent root
    apply (targetRead next).incidenceIso.lineEquiv.injective
    rw [cancellation next, pieceReader_interface, interfaces, pieceReader_interface, cancellationRoot]
  have terminalRootLabel (line : ((priorSequence two previous first).pieces
      (equation587TerminalPositiveLayer (prefixLayer two))).1.data.incidence.Line)
      (root : ((priorSequence two previous first).pieces
        (equation587TerminalPositiveLayer (prefixLayer two))).1.data.layers.IsRootLine line) :
      ((priorSequence two previous second).pieces (equation587TerminalPositiveLayer (prefixLayer two))).1.labels
        ((prefixIso (equation587TerminalPositiveLayer (prefixLayer two))).incidenceIso.lineEquiv line) =
      ((priorSequence two previous first).pieces (equation587TerminalPositiveLayer (prefixLayer two))).1.labels line := by
    let current := includePiece (ell := ell) (equation587TerminalPositiveLayer (prefixLayer two))
    let top := equation587TerminalPositiveLayer ell
    have adjacent : current.1 + 1 = top.1 := by dsimp [current, top, includePiece, prefixLayer]; omega
    let sourceRoot := (sourceRead (equation587TerminalPositiveLayer (prefixLayer two))).rootLineEquiv ⟨line, root⟩
    have square := congrArg ((target two retained secondIncluded second).pieces top).1.labels
      (interfaces current top adjacent sourceRoot)
    rw [Section15StructuralSequence.interfaceLineEquiv_label] at square
    have label := square.symm.trans ((terminalLabels
      ((source two retained firstIncluded first).interfaceLineEquiv current top adjacent sourceRoot).1).trans
        ((source two retained firstIncluded first).interfaceLineEquiv_label current top adjacent sourceRoot))
    change ((target two retained secondIncluded second).pieces current).1.labels
        ((pieceIso current).incidenceIso.lineEquiv
          ((sourceRead (equation587TerminalPositiveLayer (prefixLayer two))).incidenceIso.lineEquiv line)) =
      ((source two retained firstIncluded first).pieces current).1.labels
        ((sourceRead (equation587TerminalPositiveLayer (prefixLayer two))).incidenceIso.lineEquiv line) at label
    rw [← cancellation (equation587TerminalPositiveLayer (prefixLayer two)) line] at label
    rw [pieceReader_labels, pieceReader_labels] at label
    exact label
  let coherent : Section5Equation588.CoherentIso
      (priorSequence two previous first) (priorSequence two previous second) :=
    ⟨prefixIso, compatible, terminalRootLabel⟩
  refine ⟨coherent, ?_⟩
  intro piece line
  obtain ⟨old, rfl⟩ := (sourceRead piece).incidenceIso.lineEquiv.surjective line
  rw [← cancellation piece old, pieceReader_labels, pieceReader_labels]
  exact coherent_piece_labels (ell := prefixLayer two) (H := previous)
    (normalizedSections parameters) first second coherent piece old

private def firstEmbedding
    (S : Section15StructuralSequence parameters ell (Finset.Icc 1 s)) :
    (S.pieces (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd ↪
      S.terminalAnchoredCandidate.data.incidence.BottomEnd :=
  ⟨Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw S, Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw_injective⟩

variable (globalIso : InitialGainMoleculeIso
    (decoratedErrorSource two retained previous firstIncluded first)
    (decoratedErrorSource two retained previous secondIncluded second))
  (owners : ∀ piece line,
    Section15StructuralEngine.equation588PieceLineToCandidateRaw (target two retained secondIncluded second) piece
        ((pieceIso piece).incidenceIso.lineEquiv line) =
      globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (Section15StructuralEngine.equation588PieceLineToCandidateRaw (source two retained firstIncluded first) piece line))

include owners in
private theorem first_end_owner
    (edge : ((source two retained firstIncluded first).pieces (equation588FirstPositiveLayer ell)).1.data.incidence.BottomEnd) :
    firstEmbedding (target two retained secondIncluded second)
        ((pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.bottomEndEquiv edge) =
      globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv
        (firstEmbedding (source two retained firstIncluded first) edge) := by
  apply (target two retained secondIncluded second).terminalAnchoredCandidate.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change (target two retained secondIncluded second).terminalAnchoredCandidate.data.incidence.lineOfEdge
      (firstEmbedding (target two retained secondIncluded second)
        ((pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.bottomEndEquiv edge)).1 =
    (target two retained secondIncluded second).terminalAnchoredCandidate.data.incidence.lineOfEdge
      (globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv
        (firstEmbedding (source two retained firstIncluded first) edge)).1
  have localMap : ((target two retained secondIncluded second).pieces
      (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge
        ((pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.bottomEndEquiv edge).1 =
      (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.lineEquiv
        (((source two retained firstIncluded first).pieces
          (equation588FirstPositiveLayer ell)).1.data.incidence.lineOfEdge edge.1) :=
    (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.lineOfEdge_map edge.1
  have globalMap := globalIso.moleculeIso.dataIso.incidenceIso.lineOfEdge_map
    (firstEmbedding (source two retained firstIncluded first) edge).1
  exact (Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge (target two retained secondIncluded second)
      ((pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.bottomEndEquiv edge)).trans
    ((congrArg (Section15StructuralEngine.equation588PieceLineToCandidateRaw (target two retained secondIncluded second)
      (equation588FirstPositiveLayer ell)) localMap).trans
      ((owners (equation588FirstPositiveLayer ell) _).trans
        ((congrArg globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
          (Section15StructuralEngine.equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge (source two retained firstIncluded first) edge)).symm.trans
          globalMap.symm)))

include owners in
private theorem first_gain_map :
    (errorSourceInitialGain two retained previous firstIncluded first).ends.map
      (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.bottomEndEquiv.toEmbedding =
    (errorSourceInitialGain two retained previous secondIncluded second).ends := by
  apply Finset.map_injective (firstEmbedding (target two retained secondIncluded second))
  have commuting : ((errorSourceInitialGain two retained previous firstIncluded first).ends.map
      (pieceIso (equation588FirstPositiveLayer ell)).incidenceIso.bottomEndEquiv.toEmbedding).map
        (firstEmbedding (target two retained secondIncluded second)) =
      ((errorSourceInitialGain two retained previous firstIncluded first).ends.map
        (firstEmbedding (source two retained firstIncluded first))).map
        globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv.toEmbedding :=
    Finset.map_comm (fun edge =>
      first_end_owner two retained firstIncluded secondIncluded first second pieceIso globalIso owners edge)
  exact commuting.trans globalIso.gain_map

include interfaces terminalLabels globalIso owners in
private theorem prefix_eq_of_recovered : first = second := by
  obtain ⟨coherent, labels⟩ := prefix_coherent two retained firstIncluded secondIncluded first second
    pieceIso interfaces terminalLabels
  let piece := equation588FirstPositiveLayer ell
  have gains := first_gain_map two retained firstIncluded secondIncluded first second pieceIso globalIso owners
  have gainLabels : (errorSourceInitialGain two retained previous firstIncluded first).labelSet
      ((source two retained firstIncluded first).pieces piece).1 =
    (errorSourceInitialGain two retained previous secondIncluded second).labelSet
      ((target two retained secondIncluded second).pieces piece).1 := by
    unfold InitialGainSet.labelSet
    rw [← gains, Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro edge _
    simp only [piece, Function.comp_apply, Equiv.toEmbedding_apply, RawIncidenceIso.coe_bottomEndEquiv,
      RawIncidenceIso.lineOfEdge_map]
    exact (labels (equation588FirstPositiveLayer (prefixLayer two)) _).symm
  have pieces : ((source two retained firstIncluded first).pieces piece).1 =
      ((target two retained secondIncluded second).pieces piece).1 :=
    (lower_piece two retained firstIncluded first (equation588FirstPositiveLayer (prefixLayer two))).trans
      ((coherent_piece_eq (ell := prefixLayer two) (H := previous)
        (normalizedSections parameters) first second coherent
        (equation588FirstPositiveLayer (prefixLayer two))).trans
        (lower_piece two retained secondIncluded second (equation588FirstPositiveLayer (prefixLayer two))).symm)
  have roots : (source two retained firstIncluded first).roots (equation588ZeroRootIndex ell) =
      (target two retained secondIncluded second).roots (equation588ZeroRootIndex ell) := by
    rw [← errorSourceInitialGain_support, ← errorSourceInitialGain_support]
    exact congrArg₂ (fun (left right : Finset ℕ) => left ∪ right)
      (congrArg initialLinkLabelSet pieces) gainLabels
  rw [errorSourceSequence_roots two retained previous firstIncluded first _ (Nat.zero_le _),
    errorSourceSequence_roots two retained previous secondIncluded second _ (Nat.zero_le _)] at roots
  exact sourceChoice_eq_of_coherent_and_initialRoots (ell := prefixLayer two) (H := previous)
    (normalizedSections parameters) first second coherent roots

end SamePrevious

/-- At the same original retained error terminal, a genuine decorated whole
isomorphism determines the entire literal previous set and corrected prefix,
including its isolated initial vertices. Fullness is required only of the
actual prefix pieces; the retained terminal supplies its original fullness. -/
theorem fixedRetained_prefixChoice_eq
    (first second : Σ previous : {previous : Finset ℕ //
        previous ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet},
      SourceChoice (normalizedSections parameters) (ell.1 - 1) previous.1)
    (firstFull : ∀ piece, ((priorSequence two first.1.1 first.2).pieces piece).1.data.IsFull)
    (secondFull : ∀ piece, ((priorSequence two second.1.1 second.2).pieces piece).1.data.IsFull)
    (globalIso : InitialGainMoleculeIso
      (decoratedErrorSource two retained first.1.1 first.1.2 first.2)
      (decoratedErrorSource two retained second.1.1 second.1.2 second.2)) : first = second := by
  rcases first with ⟨⟨firstPrevious, firstIncluded⟩, first⟩
  rcases second with ⟨⟨secondPrevious, secondIncluded⟩, second⟩
  obtain ⟨pieceIso, owners, interfaces, _marks, terminalLabels, previousEq⟩ :=
    Section5ExceptionalTerminalSourceRecovery.fixedErrorTerminal_recoveredPieces_and_previousRoots
      (errorSourceSequence two retained firstPrevious firstIncluded first)
      (errorSourceSequence two retained secondPrevious secondIncluded second)
      (errorSourceSequence_isFull two retained firstPrevious firstIncluded first firstFull)
      (errorSourceSequence_isFull two retained secondPrevious secondIncluded second secondFull)
      two (by rw [errorSourceSequence_top]; exact (fullErrorRetainedRepresentative_conditions retained).1.1)
      ((errorSourceSequence_top two retained firstPrevious firstIncluded first).trans
        (errorSourceSequence_top two retained secondPrevious secondIncluded second).symm)
      globalIso.moleculeIso
  rw [errorSourceSequence_roots two retained firstPrevious firstIncluded first _ le_rfl,
    errorSourceSequence_roots two retained secondPrevious secondIncluded second _ le_rfl] at previousEq
  have previousRead : firstPrevious = secondPrevious :=
    (priorSequence two firstPrevious first).terminalRoot_eq.symm.trans
      (previousEq.trans (priorSequence two secondPrevious second).terminalRoot_eq)
  subst secondPrevious
  have equal := prefix_eq_of_recovered two retained firstIncluded secondIncluded first second
    pieceIso interfaces terminalLabels globalIso owners
  cases equal
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorSourceFaithfulness
