module

public import Boltzmann.HardSphere.Equation588CandidateMoleculeData
public import Boltzmann.HardSphere.Equation588CandidateAtomLayerEquiv
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv
public import Boltzmann.Molecule.LayerCutMolecule

/-!
The actual temporal cut of an arbitrary exact regular sequence's candidate
recovers the full atom, port and line carriers of the selected source piece.
All restrictions use the genuine candidate atom-layer and occurring-line
laws. No inherited label kernel, labeled candidate, edge equivalence, or
cut-isomorphism premise is used. This is only a carrier and incidence step
toward the other direction of the layer merge in equation (5.88).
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

/-- The complete actual cut atom carrier decodes to the selected piece. -/
def equation588CandidateLayerCutAtomEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Atom ≃
        (sequence.pieces piece).1.data.incidence.Atom :=
  ((equation588CandidateMoleculeData sequence).layerCutAtomEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceAtomEquivCandidateAtomsAt sequence piece).symm

/-- The inverse preserves the literal fixed names of both constructions. -/
@[simp] theorem equation588CandidateLayerCutAtomEquiv_symm
    (atom : (sequence.pieces piece).1.data.incidence.Atom) :
    (equation588CandidateLayerCutAtomEquiv sequence piece).symm atom =
      (equation588CandidateMoleculeData sequence).layerCutAtomEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceAtomEquivCandidateAtomsAt sequence piece atom) := rfl

/-- Atom kind commutes through the complete actual cut atom equivalence. -/
theorem equation588CandidateLayerCutAtomEquiv_kind
    (atom : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Atom) :
    (sequence.pieces piece).1.data.incidence.atomKind
        (equation588CandidateLayerCutAtomEquiv sequence piece atom) =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.atomKind atom := by
  obtain ⟨sourceAtom, rfl⟩ :=
    (equation588CandidateLayerCutAtomEquiv sequence piece).symm.surjective atom
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutAtomEquiv_symm]
  change _ = ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).atomKind _
  rw [MoleculeData.layerCutRawIncidence_atomKind_naming]
  change _ = (equation588CandidateRawIncidence sequence).atomKind
    (equation588TaggedAtomEquivIdentity sequence ⟨piece, sourceAtom⟩)
  rw [equation588CandidateRawIncidence_atomKind_naming]
  rfl

/-- Restricting the full tagged-port carrier retains exactly all ports
whose actual candidate atom lies in the selected physical layer. -/
def equation588PiecePortEquivCandidateLayerPort :
    (sequence.pieces piece).1.data.incidence.Port ≃
      (equation588CandidateMoleculeData sequence).LayerPort
        (equation588CandidatePieceLayer piece) :=
  Equiv.ofBijective
    (fun port => ⟨equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩, by
      change (equation588CandidateLayerData sequence).atomLayer
        ((equation588CandidateRawIncidence sequence).portAtom _) = _
      rw [equation588CandidateRawIncidence_portAtom_naming,
        equation588CandidateAtomLayer_tagged]
      rfl⟩)
    ⟨by
      intro first second equal
      have taggedEqual : (⟨piece, first⟩ : Equation588TaggedPort sequence) =
          ⟨piece, second⟩ :=
        (equation588TaggedPortEquivIdentity sequence).injective
          (congrArg Subtype.val equal)
      simpa using taggedEqual,
    by
      intro target
      let tagged := (equation588TaggedPortEquivIdentity sequence).symm target.1
      have rawName : equation588TaggedPortEquivIdentity sequence tagged = target.1 :=
        (equation588TaggedPortEquivIdentity sequence).apply_symm_apply target.1
      have layerName : (equation588CandidateLayerData sequence).atomLayer
          ((equation588CandidateRawIncidence sequence).portAtom
            (equation588TaggedPortEquivIdentity sequence tagged)) =
          equation588CandidatePieceLayer piece := by
        rw [rawName]
        exact target.2
      rcases tagged with ⟨taggedPiece, taggedPort⟩
      rw [equation588CandidateRawIncidence_portAtom_naming,
        equation588CandidateAtomLayer_tagged] at layerName
      have taggedPieceEq : taggedPiece = piece :=
        Subtype.ext (congrArg Subtype.val layerName)
      subst taggedPiece
      exact ⟨taggedPort, Subtype.ext rawName⟩⟩

/-- The restricted port equivalence retains its entire tagged raw identity. -/
@[simp] theorem equation588PiecePortEquivCandidateLayerPort_val
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588PiecePortEquivCandidateLayerPort sequence piece port).1 =
      equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩ := rfl

/-- The restricted candidate atom of a source port is the exact source
atom image, including the complete layer-membership subtype. -/
@[simp] theorem equation588PiecePortEquivCandidateLayerPort_atom
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateMoleculeData sequence).layerPortAtom
        (equation588CandidatePieceLayer piece)
        (equation588PiecePortEquivCandidateLayerPort sequence piece port) =
      equation588PieceAtomEquivCandidateAtomsAt sequence piece
        ((sequence.pieces piece).1.data.incidence.portAtom port) := by
  apply Subtype.ext
  change (equation588CandidateRawIncidence sequence).portAtom
      (equation588TaggedPortEquivIdentity sequence ⟨piece, port⟩) = _
  rw [equation588CandidateRawIncidence_portAtom_naming]
  rfl

/-- The complete actual cut port carrier decodes to the selected piece. -/
def equation588CandidateLayerCutPortEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port ≃
        (sequence.pieces piece).1.data.incidence.Port :=
  ((equation588CandidateMoleculeData sequence).layerCutPortEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PiecePortEquivCandidateLayerPort sequence piece).symm

/-- The inverse port map keeps the exact candidate and actual-cut names. -/
@[simp] theorem equation588CandidateLayerCutPortEquiv_symm
    (port : (sequence.pieces piece).1.data.incidence.Port) :
    (equation588CandidateLayerCutPortEquiv sequence piece).symm port =
      (equation588CandidateMoleculeData sequence).layerCutPortEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PiecePortEquivCandidateLayerPort sequence piece port) := rfl

/-- Every actual cut port retains its source piece's top/bottom side. -/
theorem equation588CandidateLayerCutPortEquiv_side
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    (sequence.pieces piece).1.data.incidence.portSide
        (equation588CandidateLayerCutPortEquiv sequence piece port) =
      ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
        (equation588CandidateMoleculeData_wellFormed sequence)
        (equation588CandidatePieceLayer piece)).incidence.portSide port := by
  obtain ⟨sourcePort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutPortEquiv_symm]
  change _ = ((equation588CandidateMoleculeData sequence).layerCutRawIncidence
    (equation588CandidateMoleculeData_wellFormed sequence)
    (equation588CandidatePieceLayer piece)
    ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
      (equation588CandidatePieceLayer piece))).portSide _
  rw [MoleculeData.layerCutRawIncidence_portSide_naming]
  change _ = (equation588CandidateRawIncidence sequence).portSide
    (equation588TaggedPortEquivIdentity sequence ⟨piece, sourcePort⟩)
  rw [equation588CandidateRawIncidence_portSide_naming]
  rfl

/-- The full port-to-atom square commutes, not merely its cardinalities. -/
theorem equation588CandidateLayerCutPortEquiv_atom
    (port : ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Port) :
    (sequence.pieces piece).1.data.incidence.portAtom
        (equation588CandidateLayerCutPortEquiv sequence piece port) =
      equation588CandidateLayerCutAtomEquiv sequence piece
        (((equation588CandidateMoleculeData sequence).layerCutMoleculeData
          (equation588CandidateMoleculeData_wellFormed sequence)
          (equation588CandidatePieceLayer piece)).incidence.portAtom port) := by
  obtain ⟨sourcePort, rfl⟩ :=
    (equation588CandidateLayerCutPortEquiv sequence piece).symm.surjective port
  rw [Equiv.apply_symm_apply, equation588CandidateLayerCutPortEquiv_symm]
  change _ = equation588CandidateLayerCutAtomEquiv sequence piece
    (((equation588CandidateMoleculeData sequence).layerCutRawIncidence
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)
      ((equation588CandidateMoleculeData sequence).layerCutInitialLinkCount
        (equation588CandidatePieceLayer piece))).portAtom _)
  rw [MoleculeData.layerCutRawIncidence_portAtom_naming,
    equation588PiecePortEquivCandidateLayerPort_atom]
  change _ = equation588CandidateLayerCutAtomEquiv sequence piece
    ((equation588CandidateLayerCutAtomEquiv sequence piece).symm _)
  rw [Equiv.apply_symm_apply]

/-- The complete actual cut line carrier recovers every source-piece line,
including the lines whose selected occurrence has no atom. -/
def equation588CandidateLayerCutLineEquiv :
    ((equation588CandidateMoleculeData sequence).layerCutMoleculeData
      (equation588CandidateMoleculeData_wellFormed sequence)
      (equation588CandidatePieceLayer piece)).incidence.Line ≃
        (sequence.pieces piece).1.data.incidence.Line :=
  ((equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
    (equation588CandidatePieceLayer piece)).symm.trans
      (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece).symm

/-- The inverse line map keeps the exact fixed-piece quotient-line name. -/
@[simp] theorem equation588CandidateLayerCutLineEquiv_symm
    (line : (sequence.pieces piece).1.data.incidence.Line) :
    (equation588CandidateLayerCutLineEquiv sequence piece).symm line =
      (equation588CandidateMoleculeData sequence).layerCutLineEquivIdentity
        (equation588CandidatePieceLayer piece)
        (equation588PieceLineEquivCandidateLinesOccurringAt sequence piece line) := rfl

end

end Boltzmann.HardSphere
