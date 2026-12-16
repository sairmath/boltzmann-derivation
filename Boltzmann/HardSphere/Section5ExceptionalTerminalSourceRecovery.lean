module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalCut
public import Boltzmann.HardSphere.Section15TerminalAnchoredRoots
public import Boltzmann.HardSphere.ExactDefinition57Definition320ErrorFBaseBridge
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualFaithfulnessProved
public import Boltzmann.Molecule.Section5LayerCutNaturality

/-!
# Recover the original prefix interface at a fixed error terminal

Fix one original error-terminal representative, hence one existing
class/permutation coordinate. A genuine rooted whole isomorphism recovers
every complete original piece and its owner map through the actual native
cuts. The original previous-label subset is exactly the set of top-piece
lines crossing the preceding global layer. This structural characterization
and the existing error-component rigidity recover the literal preceding
root set, without assuming a coherent source map or equality of marks.

The recovered interface squares feed the existing regular-prefix source
faithfulness theorem. No outer orbit is reindexed here: the original error
class, nonroot permutations and inverse factorial remain unchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalSourceRecovery
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem interface_owner
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (root : RootLine (sequence.pieces current).1.data.layers) :
    equation588PieceLineToCandidateRaw sequence current root.1 =
      equation588PieceLineToCandidateRaw sequence next
        (sequence.interfaceLineEquiv current next adjacent root).1 :=
  congrArg (equation588PushoutLineEquivIdentity sequence)
    (equation588PushoutLineMk_interface_eq sequence current next adjacent root)

private theorem previous_iff_crossing
    (sequence : Section15StructuralSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : (sequence.pieces next).1.data.incidence.Line) :
    (sequence.pieces next).1.labels line ∈ sequence.roots (equation587PreviousRootIndex next) ↔
      (equation588CandidateLayerData sequence).LineCrossesAt
        (equation588PieceLineToCandidateRaw sequence next line) (equation588CandidatePieceLayer current) := by
  have indices := equation587CurrentRootIndex_eq_previousRootIndex_of_succ current next adjacent
  constructor
  · intro member
    have selected : line ∈ (sequence.pieces next).1.labels.linesLabeledBy
        (sequence.roots (equation587CurrentRootIndex current)) := by
      rw [indices]
      exact ((sequence.pieces next).1.labels.mem_linesLabeledBy _ _).mpr member
    let root := (sequence.interfaceLineEquiv current next adjacent).symm ⟨line, selected⟩
    have owner : equation588PieceLineToCandidateRaw sequence current root.1 =
        equation588PieceLineToCandidateRaw sequence next line := by
      rw [interface_owner sequence current next adjacent root]
      exact congrArg (equation588PieceLineToCandidateRaw sequence next)
        (congrArg Subtype.val ((sequence.interfaceLineEquiv current next adjacent).apply_symm_apply
          ⟨line, selected⟩))
    rw [← owner]
    exact ((equation588CandidateLayerData sequence).mem_linesCrossingAt _ _).mp
      (equation588RootLineEquivCandidateLinesCrossingAt sequence current root).2
  · intro crossing
    obtain ⟨root, same⟩ := (equation588RootLineEquivCandidateLinesCrossingAt sequence current).surjective
      ⟨equation588PieceLineToCandidateRaw sequence next line,
        ((equation588CandidateLayerData sequence).mem_linesCrossingAt _ _).mpr crossing⟩
    have owner : equation588PieceLineToCandidateRaw sequence current root.1 =
        equation588PieceLineToCandidateRaw sequence next line := congrArg Subtype.val same
    have sameLine : (sequence.interfaceLineEquiv current next adjacent root).1 = line :=
      equation588PieceLineToCandidateRaw_injective sequence next
        ((interface_owner sequence current next adjacent root).symm.trans owner)
    have member := ((sequence.pieces next).1.labels.mem_linesLabeledBy _ _).mp
      (sequence.interfaceLineEquiv current next adjacent root).2
    simpa only [sameLine, indices] using member

private theorem same_error_labels
    {caps : Definition57Parameters} {layer : ℕ} {roots : Finset ℕ}
    {source target : LabeledMolecule}
    (member : Definition57ExactIsFErrorRepresentativeAtRoot caps layer roots source)
    (same : source = target) (iso : LabeledMoleculeIso source target) :
    ∀ line, target.labels (iso.dataIso.incidenceIso.lineEquiv line) = source.labels line := by
  subst target
  intro line
  obtain ⟨root, isRoot, sameComponent⟩ :=
    member.1.2.2.2.1 (definition57ExactComponentOfLine source line)
  exact congrArg source.labels (fixedLineActionPropagatesAcrossExactComponent source iso.dataIso root line
    (source.labels.injective (iso.rootLabel_map root isRoot)) sameComponent)

/-- At a fixed original error-terminal coordinate, a genuine rooted whole
isomorphism recovers complete pieces, all interface and previous-mark maps,
and the SAME literal root set of the preceding regular source. Fullness is
required on the original pieces; no terminal regularity, coherent map or
mark-equality premise is present. The nonempty-prefix case is `2 ≤ ell`;
the single-layer leaf is handled by original realizing-forest uniqueness. -/
theorem fixedErrorTerminal_recoveredPieces_and_previousRoots
    (source target : Section15StructuralSequence parameters ell H)
    (sourceFull : ∀ piece, (source.pieces piece).1.data.IsFull)
    (targetFull : ∀ piece, (target.pieces piece).1.data.IsFull)
    (two : 2 ≤ ell.1)
    (member : Definition57ExactIsFErrorRepresentativeAtRoot
      (parameters.definition57ParametersAt ell) ell.1 H
      (source.pieces (equation587TerminalPositiveLayer ell)).1)
    (sameTerminal : (source.pieces (equation587TerminalPositiveLayer ell)).1 =
      (target.pieces (equation587TerminalPositiveLayer ell)).1)
    (globalIso : LabeledMoleculeIso source.terminalAnchoredCandidate target.terminalAnchoredCandidate) :
    ∃ pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
        MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data,
      (∀ piece line,
        equation588PieceLineToCandidateRaw target piece ((pieceIso piece).incidenceIso.lineEquiv line) =
          globalIso.dataIso.incidenceIso.lineEquiv (equation588PieceLineToCandidateRaw source piece line)) ∧
      (∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
          (root : RootLine (source.pieces current).1.data.layers),
        (pieceIso next).incidenceIso.lineEquiv ((source.interfaceLineEquiv current next adjacent root).1) =
          (target.interfaceLineEquiv current next adjacent ((pieceIso current).rootLineEquiv root)).1) ∧
      (∀ (current next : PositiveCumulantLayerIndex ell.1) (_adjacent : current.1 + 1 = next.1)
          (line : (source.pieces next).1.data.incidence.Line),
        (target.pieces next).1.labels ((pieceIso next).incidenceIso.lineEquiv line) ∈
            target.roots (equation587PreviousRootIndex next) ↔
          (source.pieces next).1.labels line ∈ source.roots (equation587PreviousRootIndex next)) ∧
      (∀ line : (source.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
        (target.pieces (equation587TerminalPositiveLayer ell)).1.labels
          ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
            (source.pieces (equation587TerminalPositiveLayer ell)).1.labels line) ∧
      source.roots (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) =
        target.roots (equation587PreviousRootIndex (equation587TerminalPositiveLayer ell)) := by
  choose sourceCut sourceLine _sourceLink using fun piece =>
    Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso source piece sourceFull
  choose targetCut targetLine _targetLink using fun piece =>
    Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso target piece targetFull
  let pieceIso := fun piece => ((sourceCut piece).symm.trans
    (MoleculeDataIso.Section5LayerCut.dataIso globalIso.dataIso
      (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target))).trans
        (targetCut piece)
  have owners (piece : PositiveCumulantLayerIndex ell.1)
      (line : (source.pieces piece).1.data.incidence.Line) :
      equation588PieceLineToCandidateRaw target piece ((pieceIso piece).incidenceIso.lineEquiv line) =
        globalIso.dataIso.incidenceIso.lineEquiv (equation588PieceLineToCandidateRaw source piece line) := by
    let cutLine := (sourceCut piece).incidenceIso.lineEquiv.symm line
    let cutMap := MoleculeDataIso.Section5LayerCut.rawLineEquiv globalIso.dataIso
      (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target)
    change equation588PieceLineToCandidateRaw target piece
      ((targetCut piece).incidenceIso.lineEquiv (cutMap cutLine)) = _
    rw [targetLine piece]
    have decoded := MoleculeDataIso.Section5LayerCut.rawLineEquiv_decode globalIso.dataIso
      (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target) cutLine
    refine decoded.trans (congrArg globalIso.dataIso.incidenceIso.lineEquiv ?_)
    exact (sourceLine piece cutLine).symm.trans
      (congrArg (equation588PieceLineToCandidateRaw source piece)
        ((sourceCut piece).incidenceIso.lineEquiv.apply_symm_apply line))
  have interfaces (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (root : RootLine (source.pieces current).1.data.layers) :
      (pieceIso next).incidenceIso.lineEquiv ((source.interfaceLineEquiv current next adjacent root).1) =
        (target.interfaceLineEquiv current next adjacent ((pieceIso current).rootLineEquiv root)).1 := by
    apply equation588PieceLineToCandidateRaw_injective target next
    rw [owners next]
    rw [← interface_owner source current next adjacent root]
    rw [← owners current]
    exact interface_owner target current next adjacent ((pieceIso current).rootLineEquiv root)
  have marks (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : (source.pieces next).1.data.incidence.Line) :
      (target.pieces next).1.labels ((pieceIso next).incidenceIso.lineEquiv line) ∈
          target.roots (equation587PreviousRootIndex next) ↔
        (source.pieces next).1.labels line ∈ source.roots (equation587PreviousRootIndex next) := by
    rw [previous_iff_crossing target current next adjacent, previous_iff_crossing source current next adjacent]
    rw [owners next]
    exact MoleculeDataIso.Section5LayerCut.lineCrossesAt_iff globalIso.dataIso
      (equation588CandidatePieceLayer current) (equation588CandidatePieceLayer current) rfl
      (equation588PieceLineToCandidateRaw source next line)
  let top := equation587TerminalPositiveLayer ell
  have terminalRoots (line : (source.pieces top).1.data.incidence.Line)
      (root : (source.pieces top).1.data.layers.IsRootLine line) :
      (target.pieces top).1.labels ((pieceIso top).incidenceIso.lineEquiv line) =
        (source.pieces top).1.labels line := by
    have globalRoot : source.terminalAnchoredCandidate.data.layers.IsRootLine
        (equation588PieceLineToCandidateRaw source top line) :=
      ((equation588CandidateLayerData source).mem_rootLines _).mp
        (equation588TerminalRootLineEquivCandidateRootLines source ⟨line, root⟩).2
    have labels := globalIso.rootLabel_map (equation588PieceLineToCandidateRaw source top line) globalRoot
    rw [← owners top line] at labels
    exact (target.terminalAnchoredCandidate_label_terminal ((pieceIso top).incidenceIso.lineEquiv line)).symm.trans
      (labels.trans (source.terminalAnchoredCandidate_label_terminal line))
  have terminalLabels := same_error_labels member sameTerminal ⟨pieceIso top, terminalRoots⟩
  refine ⟨pieceIso, owners, interfaces, marks, terminalLabels, ?_⟩
  let previous : PositiveCumulantLayerIndex ell.1 :=
    ⟨ell.1 - 1, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩⟩
  have adjacent : previous.1 + 1 = top.1 := by dsimp [previous, top]; omega
  ext label
  constructor
  · intro member
    obtain ⟨line, named⟩ := ((source.pieces top).1.labels.mem_labelSet label).mp
      (source.previousRoot_subset_labelSet top member)
    have original : (source.pieces top).1.labels line ∈ source.roots (equation587PreviousRootIndex top) := by
      rwa [named]
    have mapped := (marks previous top adjacent line).mpr original
    rwa [terminalLabels line, named] at mapped
  · intro member
    obtain ⟨line, named⟩ := ((target.pieces top).1.labels.mem_labelSet label).mp
      (target.previousRoot_subset_labelSet top member)
    obtain ⟨original, rfl⟩ := (pieceIso top).incidenceIso.lineEquiv.surjective line
    have mapped : (target.pieces top).1.labels ((pieceIso top).incidenceIso.lineEquiv original) ∈
        target.roots (equation587PreviousRootIndex top) := by rwa [named]
    have recovered := (marks previous top adjacent original).mp mapped
    rwa [← terminalLabels original, named] at recovered

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalSourceRecovery
