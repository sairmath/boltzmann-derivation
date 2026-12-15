module

public import Boltzmann.HardSphere.Section5ExceptionalTerminalCut
public import Boltzmann.Molecule.AllODeletionSourcePieceCutComparison

/-!
# Actual O-deleted cut comparison for the exceptional terminal splice

Feed the constructed full structural cut isomorphism to the existing
physical O-deletion comparison. The resulting complete target isomorphism
reads every original piece line and tagged initial link through the two
independently supplied genuine deletion chains. Neither terminal regularity
nor a target gate, history agreement or target isomorphism is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalCutAllO
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem candidate_full
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull) :
    (equation588CandidateMoleculeData sequence).IsFull := by
  apply (equation588CandidateRawIncidence sequence).isFull_iff_no_fixedEnd.mpr
  intro edge
  obtain ⟨slot, rfl⟩ := (equation588GlobalEdgeSlotEquivIdentity sequence).surjective edge
  rw [equation588CandidateRawIncidence_edgeForm_naming]
  rcases slot with source | bond | empty
  · exact ((sequence.pieces source.1.1).1.data.incidence.isFull_iff_no_fixedEnd.mp
      (full source.1.1)) source.1.2
  · simp only [equation588GlobalEdgeSlotForm_bond, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [equation588GlobalEdgeSlotForm_allEmpty, ne_eq, reduceCtorEq, not_false_eq_true]

/-- The original full structural splice, including an error terminal,
commutes with independent whole and piece O deletions on a regular physical
state. The complete target data, actual original particle names, original
initial-link identities and their endpoint pairs are retained. -/
theorem full_sourcePiece_cutAllO_dataIso
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Section15StructuralSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (piece : PositiveCumulantLayerIndex ell.1)
    {target pieceTarget : MoleculeData} {d : ℕ}
    (wholeDeletion : AllODeletion (equation588CandidateMoleculeData sequence) target)
    (pieceDeletion : AllODeletion (sequence.pieces piece).1.data pieceTarget)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (presentations : (equation588CandidateMoleculeData sequence).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (positive : 0 < epsilon) (dimension : 2 ≤ d)
    (state : Definition73AllEdgeRealAssociatedVariables d (equation588CandidateMoleculeData sequence).incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain
      (equation588CandidateMoleculeData sequence).layers tau)
    (distinct : Function.Injective state.2) :
    ∃ iso : MoleculeDataIso
        (target.layerCutMoleculeData wholeDeletion.target_wellFormed
          (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))) pieceTarget,
      (∀ line : pieceTarget.incidence.Line,
        ((target.layerCutLineEquivIdentity
          (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).symm
            (iso.incidenceIso.lineEquiv.symm line)).1 =
          wholeDeletion.lineEquiv (equation588PieceLineToCandidateRaw sequence piece
            (pieceDeletion.lineEquiv.symm line))) ∧
      (∀ link : pieceTarget.incidence.Link,
        ((target.layerCutInitialLinkEquivIdentity
          (AtomLayer.cast wholeDeletion.bounds_eq (equation588CandidatePieceLayer piece))).symm
            (iso.incidenceIso.linkEquiv.symm link)).1 =
          wholeDeletion.linkEquiv (equation588TaggedLinkEquivIdentity sequence
            ⟨piece, pieceDeletion.linkEquiv.symm link⟩)) := by
  obtain ⟨cutIso, originalLines, originalLinks⟩ :=
    Section5ExceptionalTerminalCut.full_nativeCut_sourcePiece_dataIso sequence piece full
  let layer := equation588CandidatePieceLayer piece
  have lowest : 1 ≤ layer.1 := (Finset.mem_Icc.mp piece.2).1
  obtain ⟨iso, lines, links⟩ :=
    wholeDeletion.exists_originalSourcePiece_cutAllO_dataIso (candidate_full sequence full)
      layer lowest cutIso pieceDeletion labels presentations tau positive dimension state regular domain distinct
  refine ⟨iso, ?_, ?_⟩
  · intro line
    let original := cutIso.incidenceIso.lineEquiv.symm (pieceDeletion.lineEquiv.symm line)
    let native := wholeDeletion.layerCutOriginalLineEquiv layer original
    have forward : iso.incidenceIso.lineEquiv native = line := by
      rw [lines]
      simp only [native, original, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have inverse : iso.incidenceIso.lineEquiv.symm line = native :=
      (iso.incidenceIso.lineEquiv.symm_apply_eq).mpr forward.symm
    rw [inverse]
    have mapped := wholeDeletion.layerCutOriginalLineEquiv_source layer original
    have encoded := originalLines original
    change equation588PieceLineToCandidateRaw sequence piece
      (cutIso.incidenceIso.lineEquiv (cutIso.incidenceIso.lineEquiv.symm
        (pieceDeletion.lineEquiv.symm line))) = _ at encoded
    rw [Equiv.apply_symm_apply] at encoded
    exact mapped.trans (congrArg wholeDeletion.lineEquiv encoded.symm)
  · intro link
    let original := cutIso.incidenceIso.linkEquiv.symm (pieceDeletion.linkEquiv.symm link)
    let native := wholeDeletion.layerCutOriginalLinkEquiv layer original
    have forward : iso.incidenceIso.linkEquiv native = link := by
      rw [links]
      simp only [native, original, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have inverse : iso.incidenceIso.linkEquiv.symm link = native :=
      (iso.incidenceIso.linkEquiv.symm_apply_eq).mpr forward.symm
    rw [inverse]
    have mapped : ((target.layerCutInitialLinkEquivIdentity
        (AtomLayer.cast wholeDeletion.bounds_eq layer)).symm native).1 =
        wholeDeletion.linkEquiv
          (((equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity layer).symm original).1 := by
      change ((target.layerCutInitialLinkEquivIdentity
        (AtomLayer.cast wholeDeletion.bounds_eq layer)).symm
        (target.layerCutInitialLinkEquivIdentity (AtomLayer.cast wholeDeletion.bounds_eq layer)
          ⟨wholeDeletion.linkEquiv
            (((equation588CandidateMoleculeData sequence).layerCutInitialLinkEquivIdentity layer).symm original).1, _⟩)).1 = _
      rw [Equiv.symm_apply_apply]
    have encoded := originalLinks original
    change equation588TaggedLinkEquivIdentity sequence
      ⟨piece, cutIso.incidenceIso.linkEquiv (cutIso.incidenceIso.linkEquiv.symm
        (pieceDeletion.linkEquiv.symm link))⟩ = _ at encoded
    rw [Equiv.apply_symm_apply] at encoded
    exact mapped.trans (congrArg wholeDeletion.linkEquiv encoded.symm)

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5ExceptionalTerminalCutAllO
