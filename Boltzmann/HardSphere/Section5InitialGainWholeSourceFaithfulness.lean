module

public import Boltzmann.HardSphere.Section5InitialGainSourceFaithfulness
public import Boltzmann.HardSphere.Section5InitialGainSourceDecoration
public import Boltzmann.HardSphere.Section5ExceptionalTerminalCut
public import Boltzmann.Molecule.Section5LayerCutNaturality
public import Boltzmann.Molecule.Definition71IsomorphismInvariance

/-!
# Recovering the complete corrected source from its actual decorated whole

Use the existing complete native cuts of full pieces. Their owner equations
produce the actual coherent piece isomorphism. The whole gain-set equation
then reflects through the injective first-piece end map. Together with the
original representative-section label rigidity this recovers all of H0,
including isolated vertices, before invoking corrected source faithfulness.
No old consumed-free source hypothesis or initial-link-only H0 is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainWholeSourceFaithfulness

open Classical Boltzmann.Molecule
open Section5Equation588 Section5InitialGainRecursiveSource Section5InitialGainSourceFaithfulness
open Equation587OriginalRecursiveChoices (Sections)

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem interface_owner
    (source : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (root : RootLine (source.pieces current).1.data.layers) :
    equation588PieceLineToCandidateRaw source current root.1 =
      equation588PieceLineToCandidateRaw source next (source.interfaceLineEquiv current next adjacent root).1 :=
  congrArg (equation588PushoutLineEquivIdentity source)
    (equation588PushoutLineMk_interface_eq source current next adjacent root)

private theorem coherent_of_full_cut
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (sourceFull : ∀ piece, (source.pieces piece).1.data.IsFull)
    (targetFull : ∀ piece, (target.pieces piece).1.data.IsFull)
    (globalIso : LabeledMoleculeIso (candidate source) (candidate target)) :
    ∃ iso : CoherentIso source target, ∀ piece line,
      equation588PieceLineToCandidateRaw target piece ((iso.pieceIso piece).incidenceIso.lineEquiv line) =
        globalIso.dataIso.incidenceIso.lineEquiv (equation588PieceLineToCandidateRaw source piece line) := by
  choose sourceCut sourceLine _sourceLink using fun piece =>
    Section15StructuralEngine.Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso
      (Section15StructuralSequence.ofRegular source) piece sourceFull
  choose targetCut targetLine _targetLink using fun piece =>
    Section15StructuralEngine.Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso
      (Section15StructuralSequence.ofRegular target) piece targetFull
  let pieceIso : ∀ piece, MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data :=
    fun piece => ((sourceCut piece).symm.trans
    (MoleculeDataIso.Section5LayerCut.dataIso globalIso.dataIso
      (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source)
      (equation588CandidateMoleculeData_wellFormed target))).trans (targetCut piece)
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
    have decoded := MoleculeDataIso.Section5LayerCut.rawLineEquiv_decode globalIso.dataIso
      (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
      (equation588CandidateMoleculeData_wellFormed source) (equation588CandidateMoleculeData_wellFormed target) cutLine
    refine (targetLine piece (cutMap cutLine)).trans
      (decoded.trans (congrArg globalIso.dataIso.incidenceIso.lineEquiv ?_))
    exact (sourceLine piece cutLine).symm.trans
      (congrArg (equation588PieceLineToCandidateRaw source piece)
        ((sourceCut piece).incidenceIso.lineEquiv.apply_symm_apply line))
  have interfaces : Equation588PiecewiseInterfaceCompatible source target pieceIso := by
    intro current next adjacent root
    apply equation588PieceLineToCandidateRaw_injective target next
    exact (owners next (source.interfaceLineEquiv current next adjacent root).1).trans
      ((congrArg globalIso.dataIso.incidenceIso.lineEquiv
        (interface_owner source current next adjacent root).symm).trans
        ((owners current root.1).symm.trans
          (interface_owner target current next adjacent ((pieceIso current).rootLineEquiv root))))
  have terminalLabels (line : (source.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line)
      (root : (source.pieces (equation587TerminalPositiveLayer ell)).1.data.layers.IsRootLine line) :
      (target.pieces (equation587TerminalPositiveLayer ell)).1.labels
        ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
        (source.pieces (equation587TerminalPositiveLayer ell)).1.labels line := by
    let top := equation587TerminalPositiveLayer ell
    have globalRoot : (candidate source).data.layers.IsRootLine
        (equation588PieceLineToCandidateRaw source top line) :=
      ((equation588CandidateLayerData source).mem_rootLines _).mp
        (equation588TerminalRootLineEquivCandidateRootLines source ⟨line, root⟩).2
    have names := globalIso.rootLabel_map (equation588PieceLineToCandidateRaw source top line) globalRoot
    rw [← owners top line] at names
    exact (candidateLineLabeling_terminal target ((pieceIso top).incidenceIso.lineEquiv line)).symm.trans
      (names.trans (candidateLineLabeling_terminal source line))
  exact ⟨⟨pieceIso, interfaces, terminalLabels⟩, owners⟩

variable (selectors : Sections parameters)
  (first second : SourceChoice selectors ell.1 H)
  (firstFull : ∀ piece, ((sequence selectors first).pieces piece).1.data.IsFull)
  (secondFull : ∀ piece, ((sequence selectors second).pieces piece).1.data.IsFull)
  (globalIso : InitialGainMoleculeIso (decoratedCandidate selectors first) (decoratedCandidate selectors second))

private abbrev firstPiece := equation588FirstPositiveLayer ell
private abbrev source := sequence selectors first
private abbrev target := sequence selectors second

private def sourceEmbedding :
    ((source selectors first).pieces (firstPiece (ell := ell))).1.data.incidence.BottomEnd ↪
      (candidate (source selectors first)).data.incidence.BottomEnd :=
  ⟨equation588FirstPieceBottomEndToCandidateRaw (source selectors first),
    equation588FirstPieceBottomEndToCandidateRaw_injective⟩

private def targetEmbedding :
    ((target selectors second).pieces (firstPiece (ell := ell))).1.data.incidence.BottomEnd ↪
      (candidate (target selectors second)).data.incidence.BottomEnd :=
  ⟨equation588FirstPieceBottomEndToCandidateRaw (target selectors second),
    equation588FirstPieceBottomEndToCandidateRaw_injective⟩

private theorem first_end_owner
    (iso : CoherentIso (source selectors first) (target selectors second))
    (owners : ∀ piece line,
      equation588PieceLineToCandidateRaw (target selectors second) piece
          ((iso.pieceIso piece).incidenceIso.lineEquiv line) =
        globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
          (equation588PieceLineToCandidateRaw (source selectors first) piece line))
    (edge : ((source selectors first).pieces (firstPiece (ell := ell))).1.data.incidence.BottomEnd) :
    targetEmbedding selectors second
        ((iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv edge) =
      globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv (sourceEmbedding selectors first edge) := by
  apply (candidate (target selectors second)).wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change (candidate (target selectors second)).data.incidence.lineOfEdge
      (targetEmbedding selectors second
        ((iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv edge)).1 =
    (candidate (target selectors second)).data.incidence.lineOfEdge
      (globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv (sourceEmbedding selectors first edge)).1
  have localMap : ((target selectors second).pieces (firstPiece (ell := ell))).1.data.incidence.lineOfEdge
      ((iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv edge).1 =
    (iso.pieceIso (firstPiece (ell := ell))).incidenceIso.lineEquiv
      (((source selectors first).pieces (firstPiece (ell := ell))).1.data.incidence.lineOfEdge edge.1) :=
    (iso.pieceIso (firstPiece (ell := ell))).incidenceIso.lineOfEdge_map edge.1
  have globalMap := globalIso.moleculeIso.dataIso.incidenceIso.lineOfEdge_map
    (sourceEmbedding selectors first edge).1
  exact (equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge (target selectors second)
      ((iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv edge)).trans
    ((congrArg (equation588PieceLineToCandidateRaw (target selectors second) (firstPiece (ell := ell)))
      localMap).trans ((owners (firstPiece (ell := ell)) _).trans
      ((congrArg globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (equation588FirstPieceBottomEndToCandidateRaw_lineOfEdge (source selectors first) edge)).symm.trans
        globalMap.symm)))

private theorem first_gain_map
    (iso : CoherentIso (source selectors first) (target selectors second))
    (owners : ∀ piece line,
      equation588PieceLineToCandidateRaw (target selectors second) piece
          ((iso.pieceIso piece).incidenceIso.lineEquiv line) =
        globalIso.moleculeIso.dataIso.incidenceIso.lineEquiv
          (equation588PieceLineToCandidateRaw (source selectors first) piece line)) :
    (initialGain selectors first).ends.map
        (iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv.toEmbedding =
      (initialGain selectors second).ends := by
  apply Finset.map_injective (targetEmbedding selectors second)
  have commuting : ((initialGain selectors first).ends.map
      (iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv.toEmbedding).map
        (targetEmbedding selectors second) =
      ((initialGain selectors first).ends.map (sourceEmbedding selectors first)).map
        globalIso.moleculeIso.dataIso.incidenceIso.bottomEndEquiv.toEmbedding :=
    Finset.map_comm (fun edge => first_end_owner selectors first second globalIso iso owners edge)
  exact commuting.trans globalIso.gain_map

private theorem gain_labels_eq
    (iso : CoherentIso (source selectors first) (target selectors second))
    (gains : (initialGain selectors first).ends.map
        (iso.pieceIso (firstPiece (ell := ell))).incidenceIso.bottomEndEquiv.toEmbedding =
      (initialGain selectors second).ends) :
    (initialGain selectors first).labelSet ((source selectors first).pieces (firstPiece (ell := ell))).1 =
      (initialGain selectors second).labelSet ((target selectors second).pieces (firstPiece (ell := ell))).1 := by
  unfold InitialGainSet.labelSet
  rw [← gains, Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro edge _
  simp only [Function.comp_apply, Equiv.toEmbedding_apply, RawIncidenceIso.coe_bottomEndEquiv,
    RawIncidenceIso.lineOfEdge_map]
  exact (coherent_piece_labels selectors first second iso (firstPiece (ell := ell)) _).symm

include firstFull secondFull globalIso

/-- A genuine decorated whole isomorphism recovers the full initial H0,
including every isolated vertex. The same cut maps also give the actual
coherent piece isomorphism used by corrected source faithfulness. -/
theorem coherent_and_initialRoots_of_decoratedIso :
    ∃ _iso : CoherentIso (sequence selectors first) (sequence selectors second),
      (sequence selectors first).roots (equation588ZeroRootIndex ell) =
        (sequence selectors second).roots (equation588ZeroRootIndex ell) := by
  obtain ⟨iso, owners⟩ := coherent_of_full_cut (sequence selectors first) (sequence selectors second)
    firstFull secondFull globalIso.moleculeIso
  refine ⟨iso, ?_⟩
  have gains := first_gain_map selectors first second globalIso iso owners
  have gainLabels := gain_labels_eq selectors first second iso gains
  have links : initialLinkLabelSet ((source selectors first).pieces (firstPiece (ell := ell))).1 =
      initialLinkLabelSet ((target selectors second).pieces (firstPiece (ell := ell))).1 :=
    congrArg initialLinkLabelSet (coherent_piece_eq selectors first second iso (firstPiece (ell := ell)))
  rw [← initialGain_support_labels selectors first, ← initialGain_support_labels selectors second]
  exact congrArg₂ (fun (left right : Finset ℕ) => left ∪ right) links gainLabels

/-- The complete actual corrected source is determined by its decorated
whole, on the original full domain and fixed original terminal labels. -/
theorem sourceChoice_eq_of_decoratedIso : first = second := by
  obtain ⟨iso, roots⟩ := coherent_and_initialRoots_of_decoratedIso selectors first second firstFull secondFull globalIso
  exact sourceChoice_eq_of_coherent_and_initialRoots selectors first second iso roots

end
end Boltzmann.HardSphere.Section5InitialGainWholeSourceFaithfulness
