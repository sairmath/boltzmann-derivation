module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutAtomPorts
public import Boltzmann.Molecule.LayerCutRawAtomOnLine
public import Boltzmann.HardSphere.Equation588CandidateLayerIncidenceEquiv
public import Boltzmann.HardSphere.OriginalAtomFreeEdgeEquiv

/-!
# Exact empty-edge recovery for a selected cut of an arbitrary candidate

The complete actual cut atom and line equivalences preserve genuine
atom-on-line incidence. Their complete atom-free line restriction, followed
by both actual line-path empty-edge equivalences, recovers EVERY empty edge
of the selected source piece. No inherited label kernel, source fullness,
edge-form isomorphism, or desired empty-carrier equivalence is assumed.

Source: Definition 3.1(1b),(2), complete printed pages 25--27, and the merge
preceding (5.88), complete pages 57--58. These carrier laws do not resolve
whether consumed fixed ends are restored by the ordinary temporal cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (piece : PositiveCumulantLayerIndex ell.1)

/-- Actual cut incidence recovers exactly the selected source incidence. -/
theorem equation588CandidateLayerCut_atomOnLine_iff
    (atom : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Atom)
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.AtomOnLine atom line ↔
      (sequence.pieces piece).1.data.incidence.AtomOnLine
        (equation588CandidateLayerCutAtomEquiv sequence piece atom)
        (equation588CandidateLayerCutLineEquiv sequence piece line) := by
  obtain ⟨sourceAtom, rfl⟩ :=
    (equation588CandidateLayerCutAtomEquiv sequence piece).symm.surjective atom
  obtain ⟨sourceLine, rfl⟩ :=
    (equation588CandidateLayerCutLineEquiv sequence piece).symm.surjective line
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    equation588CandidateLayerCutAtomEquiv_symm,
    equation588CandidateLayerCutLineEquiv_symm]
  change ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).AtomOnLine _ _ ↔ _
  rw [MoleculeData.layerCutRawIncidence_atomOnLine_naming_iff]
  exact equation588CandidateRaw_atomOnLine_encoded_iff sequence piece sourceAtom sourceLine

/-- Atom-freeness is reflected by the FULL atom and line maps, not counts. -/
theorem equation588CandidateLayerCut_atomFree_iff
    (line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line) :
    (¬ ∃ atom, ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.AtomOnLine atom line) ↔
      ¬ ∃ atom, (sequence.pieces piece).1.data.incidence.AtomOnLine atom
        (equation588CandidateLayerCutLineEquiv sequence piece line) := by
  constructor
  · intro empty bearing
    obtain ⟨atom, onLine⟩ := bearing
    apply empty
    refine ⟨(equation588CandidateLayerCutAtomEquiv sequence piece).symm atom, ?_⟩
    apply (equation588CandidateLayerCut_atomOnLine_iff sequence piece _ line).mpr
    simpa only [Equiv.apply_symm_apply] using onLine
  · intro empty bearing
    obtain ⟨atom, onLine⟩ := bearing
    exact empty ⟨equation588CandidateLayerCutAtomEquiv sequence piece atom,
      (equation588CandidateLayerCut_atomOnLine_iff sequence piece atom line).mp onLine⟩

/-- The entire atom-free line carriers correspond under the same raw map. -/
def equation588CandidateLayerCutAtomFreeLineEquiv :
    {line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line //
      ¬ ∃ atom, ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.AtomOnLine atom line} ≃
      {line : (sequence.pieces piece).1.data.incidence.Line //
        ¬ ∃ atom, (sequence.pieces piece).1.data.incidence.AtomOnLine atom line} :=
  Equiv.subtypeEquiv (equation588CandidateLayerCutLineEquiv sequence piece)
    (equation588CandidateLayerCut_atomFree_iff sequence piece)

/-- Restriction changes no actual line identity. -/
@[simp] theorem equation588CandidateLayerCutAtomFreeLineEquiv_val
    (line : {line : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line //
      ¬ ∃ atom, ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.AtomOnLine atom line}) :
    (equation588CandidateLayerCutAtomFreeLineEquiv sequence piece line).1 =
      equation588CandidateLayerCutLineEquiv sequence piece line.1 := rfl

/-- Complete empty-edge recovery uses the two genuine unique end maps. -/
def equation588CandidateLayerCutEmptyEdgeEquiv :
    {edge : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Edge //
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.edgeForm edge = .emptyEnd} ≃
      {edge : (sequence.pieces piece).1.data.incidence.Edge //
        (sequence.pieces piece).1.data.incidence.edgeForm edge = .emptyEnd} :=
  (originalAtomFreeLineEquivEmptyEdge _
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData_wellFormed
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).linePathWellFormed).symm.trans
    ((equation588CandidateLayerCutAtomFreeLineEquiv sequence piece).trans
      (originalAtomFreeLineEquivEmptyEdge _ (sequence.pieces piece).1.wellFormed.linePathWellFormed))

/-- Every recovered empty edge has exactly the recovered original owner. -/
theorem equation588CandidateLayerCutEmptyEdgeEquiv_owner
    (edge : {edge : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Edge //
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.edgeForm edge = .emptyEnd}) :
    (sequence.pieces piece).1.data.incidence.lineOfEdge
        (equation588CandidateLayerCutEmptyEdgeEquiv sequence piece edge).1 =
      equation588CandidateLayerCutLineEquiv sequence piece
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.lineOfEdge edge.1) := by
  simp only [equation588CandidateLayerCutEmptyEdgeEquiv, Equiv.trans_apply,
    originalAtomFreeLineEquivEmptyEdge_owner,
    equation588CandidateLayerCutAtomFreeLineEquiv_val,
    originalAtomFreeLineEquivEmptyEdge_symm_val]

end

end Boltzmann.HardSphere
