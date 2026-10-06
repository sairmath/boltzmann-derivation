module

public import Boltzmann.HardSphere.Section5Equation588ConsumedFreeIndex
public import Boltzmann.Molecule.Section5LayerCutNaturality

/-!
# Actual native cut/glue equivalence on coherent reversible source classes

Source: Definition 3.3, pages 26--27, the actual layer carriers (3.5)--(3.6),
page 31, and the merge underlying (5.88), pages 57--58, arXiv:2408.07818v3.
A global isomorphism is restricted to the actual layer cuts and conjugated
by the independently constructed cut-recovery isomorphisms. The interface
squares and terminal root-label compatibility are proved from the literal
owner equations. This yields a genuine bijection with the original exact-F
root fiber, without defining the source quotient through the forward map.
This is STRUCTURAL only: weighted source-domain identification, multiplicities,
initial-forest factors and the (5.90)--(5.94) transports remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- The actual adjacent interface identifies exactly one native owner. -/
theorem pieceOwner_interface
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers) :
    equation588PieceLineToCandidateRaw sequence current line.1 =
      equation588PieceLineToCandidateRaw sequence next
        (sequence.interfaceLineEquiv current next adjacent line).1 :=
  congrArg (equation588PushoutLineEquivIdentity sequence)
    (equation588PushoutLineMk_interface_eq sequence current next adjacent line)

/-- The forward interface square follows from the pointwise owner square.
No equality of intermediate literal root labels is required. -/
theorem interfaceCompatible_of_ownerMap
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ piece, MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data)
    (globalLineMap : (equation588CandidateRawIncidence source).Line →
      (equation588CandidateRawIncidence target).Line)
    (ownerMap : ∀ piece line,
      equation588PieceLineToCandidateRaw target piece ((pieceIso piece).incidenceIso.lineEquiv line) =
        globalLineMap (equation588PieceLineToCandidateRaw source piece line)) :
    Equation588PiecewiseInterfaceCompatible source target pieceIso := by
  intro current next adjacent root
  apply equation588PieceLineToCandidateRaw_injective target next
  rw [ownerMap next]
  rw [← pieceOwner_interface source current next adjacent root]
  rw [← ownerMap current]
  exact pieceOwner_interface target current next adjacent ((pieceIso current).rootLineEquiv root)

/-- The canonical cut-recovery line map decodes its SAME ambient owner. -/
theorem recoveredCutLine_owner
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    equation588PieceLineToCandidateRaw sequence piece
        (equation588CandidateLayerCutLineEquiv sequence piece line) =
      (((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)).symm line).1 := by
  obtain ⟨original, rfl⟩ := (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutLineEquiv_symm,
    Equiv.symm_apply_apply]
  rfl

/-- Conjugate the actual restriction of a global isomorphism by the two
native piece-recovery maps. All maps are independently constructed. -/
def recoveredPieceIso
    (source target : ConsumedFreeIndex parameters ell H)
    (globalIso : LabeledMoleculeIso (candidate source.sequence) (candidate target.sequence))
    (piece : PositiveCumulantLayerIndex ell.1) :
    MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data :=
  ((equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree source.sequence piece
      (source.consumedFree piece)).symm.trans
    (MoleculeDataIso.Section5LayerCut.dataIso globalIso.dataIso
      (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
      (candidate source.sequence).wellFormed (candidate target.sequence).wellFormed)).trans
        (equation588CandidateLayerCutMoleculeDataIsoOfConsumedFree target.sequence piece
          (target.consumedFree piece))

/-- The recovered per-piece map commutes pointwise with the actual global
line map. This is stronger than preservation of line cardinalities. -/
theorem recoveredPieceIso_owner
    (source target : ConsumedFreeIndex parameters ell H)
    (globalIso : LabeledMoleculeIso (candidate source.sequence) (candidate target.sequence))
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (source.pieces piece).1.data.incidence.Line) :
    equation588PieceLineToCandidateRaw target.sequence piece
        ((recoveredPieceIso source target globalIso piece).incidenceIso.lineEquiv line) =
      globalIso.dataIso.incidenceIso.lineEquiv
        (equation588PieceLineToCandidateRaw source.sequence piece line) := by
  let sourceCutLine := (equation588CandidateLayerCutLineEquiv source.sequence piece).symm line
  let cutMap := MoleculeDataIso.Section5LayerCut.rawLineEquiv globalIso.dataIso
    (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
    (candidate source.sequence).wellFormed (candidate target.sequence).wellFormed
  change equation588PieceLineToCandidateRaw target.sequence piece
    (equation588CandidateLayerCutLineEquiv target.sequence piece (cutMap sourceCutLine)) = _
  rw [recoveredCutLine_owner]
  have decoded := MoleculeDataIso.Section5LayerCut.rawLineEquiv_decode globalIso.dataIso
    (equation588CandidatePieceLayer piece) (equation588CandidatePieceLayer piece) rfl
    (candidate source.sequence).wellFormed (candidate target.sequence).wellFormed sourceCutLine
  refine decoded.trans (congrArg globalIso.dataIso.incidenceIso.lineEquiv ?_)
  exact (recoveredCutLine_owner source.sequence piece sourceCutLine).symm.trans
    (congrArg (equation588PieceLineToCandidateRaw source.sequence piece)
      ((equation588CandidateLayerCutLineEquiv source.sequence piece).apply_symm_apply line))

/-- A genuine global root-label isomorphism yields the coherent source
isomorphism, deriving rather than assuming all interface squares. -/
def coherentIsoOfGlobal
    (source target : ConsumedFreeIndex parameters ell H)
    (globalIso : LabeledMoleculeIso (candidate source.sequence) (candidate target.sequence)) :
    CoherentIso source.sequence target.sequence where
  pieceIso := recoveredPieceIso source target globalIso
  compatible := interfaceCompatible_of_ownerMap source.sequence target.sequence
    (recoveredPieceIso source target globalIso) globalIso.dataIso.incidenceIso.lineEquiv
      (recoveredPieceIso_owner source target globalIso)
  terminalRootLabel line root := by
    let piece := equation587TerminalPositiveLayer ell
    let sourceRoot : RootLine (source.pieces piece).1.data.layers := ⟨line, root⟩
    have globalRoot : (candidate source.sequence).data.layers.IsRootLine
        (equation588PieceLineToCandidateRaw source.sequence piece line) :=
      ((equation588CandidateLayerData source.sequence).mem_rootLines _).mp
        (equation588TerminalRootLineEquivCandidateRootLines source.sequence sourceRoot).2
    have labels := globalIso.rootLabel_map
      (equation588PieceLineToCandidateRaw source.sequence piece line) globalRoot
    rw [← recoveredPieceIso_owner source target globalIso piece line] at labels
    have targetLabel := candidateLineLabeling_terminal target.sequence
      ((recoveredPieceIso source target globalIso piece).incidenceIso.lineEquiv line)
    have sourceLabel := candidateLineLabeling_terminal source.sequence line
    exact targetLabel.symm.trans (labels.trans sourceLabel)

/-- EXACT correspondence of the genuine coherent relation with the
Definition-3.3 equivalence of native candidates with free consumed ends. -/
theorem coherentIso_nonempty_iff_candidateEquivalent
    (source target : ConsumedFreeIndex parameters ell H) :
    Nonempty (CoherentIso source.sequence target.sequence) ↔
      LabeledMoleculeEquivalent (candidate source.sequence) (candidate target.sequence) :=
  ⟨fun ⟨iso⟩ => ⟨iso.candidateIso⟩, fun ⟨iso⟩ => ⟨coherentIsoOfGlobal source target iso⟩⟩

/-- The coherent consumed-free source-class map is injective by actual native
cutting, not by defining source equality from the forward map. -/
theorem ConsumedFreeIndex.classToRootFiber_injective :
    Function.Injective (ConsumedFreeIndex.classToRootFiber (parameters := parameters) (ell := ell) (H := H)) := by
  intro source target
  induction source using Quotient.inductionOn with
  | h source =>
      induction target using Quotient.inductionOn with
      | h target =>
          intro equal
          apply Quotient.sound
          have equivalent : LabeledMoleculeEquivalent (candidate source.sequence) (candidate target.sequence) :=
            Quotient.exact (congrArg Subtype.val equal)
          exact (coherentIso_nonempty_iff_candidateEquivalent source target).mpr equivalent

/-- The complete STRUCTURAL correspondence on reversible native coherent
interfaces at the exact terminal root finset. Weighted sums, intermediate
label multiplicities and integration transport remain separate obligations. -/
def ConsumedFreeIndex.classEquivRootFiber : ConsumedFreeIndex.Class parameters ell H ≃
    Proposition325SourceExactFRootFiber parameters ell H :=
  Equiv.ofBijective ConsumedFreeIndex.classToRootFiber
    ⟨ConsumedFreeIndex.classToRootFiber_injective, ConsumedFreeIndex.classToRootFiber_surjective⟩

end
end Boltzmann.HardSphere.Section5Equation588
