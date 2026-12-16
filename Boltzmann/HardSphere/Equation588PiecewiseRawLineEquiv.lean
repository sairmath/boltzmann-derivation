module

public import Boltzmann.HardSphere.Equation588PiecewisePushoutEquiv
public import Boltzmann.HardSphere.Equation588CandidateOccurringLineEquiv

/-!
# Exact implemented-line transport under compatible piece isomorphisms

Source: particle lines in Definition 3.1(2), printed page 26; adjacent
merging before (5.88), printed pages 57--58, of the locked v3 paper.

The complete abstract line equivalence crosses BOTH independently chosen
quotient-to-Identity bridges to the actual candidate raw line carriers.
Forward and inverse identity laws are explicit. Every fixed-piece
projection commutes with its actual piecewise line map, and the inverse
uses that map's actual inverse. No canonical finite enumeration is silently
identified and no equal-cardinality replacement is used.

Inputs are actual piece MoleculeDataIso maps and the displayed forward
interface compatibility. No extra label kernel, forest, or full candidate
isomorphism is assumed. No arbitrary source-class descent is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (pieceIso : ∀ k : PositiveCumulantLayerIndex ell.1,
  MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
variable (hcompatible : Equation588PiecewiseInterfaceCompatible source target pieceIso)

def equation588CandidateRawLineEquivOfPieceIso :
    (equation588CandidateRawIncidence source).Line ≃
      (equation588CandidateRawIncidence target).Line :=
  (equation588PushoutLineEquivIdentity source).symm.trans
    ((equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible).trans
      (equation588PushoutLineEquivIdentity target))

@[simp] theorem equation588CandidateRawLineEquivOfPieceIso_identity
    (line : Equation588PushoutLine source) :
    equation588CandidateRawLineEquivOfPieceIso source target pieceIso hcompatible
        (equation588PushoutLineEquivIdentity source line) =
      equation588PushoutLineEquivIdentity target
        (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible line) := by
  change equation588PushoutLineEquivIdentity target
    (equation588PushoutLineEquivOfPieceIso source target pieceIso hcompatible
      ((equation588PushoutLineEquivIdentity source).symm
        (equation588PushoutLineEquivIdentity source line))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem equation588CandidateRawLineEquivOfPieceIso_symm_identity
    (line : Equation588PushoutLine target) :
    (equation588CandidateRawLineEquivOfPieceIso
        source target pieceIso hcompatible).symm
        (equation588PushoutLineEquivIdentity target line) =
      equation588PushoutLineEquivIdentity source
        ((equation588PushoutLineEquivOfPieceIso
          source target pieceIso hcompatible).symm line) := by
  apply (equation588CandidateRawLineEquivOfPieceIso
    source target pieceIso hcompatible).injective
  rw [Equiv.apply_symm_apply,
    equation588CandidateRawLineEquivOfPieceIso_identity, Equiv.apply_symm_apply]

@[simp] theorem equation588CandidateRawLineEquivOfPieceIso_pieceLine
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (source.pieces piece).1.data.incidence.Line) :
    equation588CandidateRawLineEquivOfPieceIso source target pieceIso hcompatible
        (equation588PieceLineToCandidateRaw source piece line) =
      equation588PieceLineToCandidateRaw target piece
        ((pieceIso piece).incidenceIso.lineEquiv line) := by
  rw [equation588PieceLineToCandidateRaw,
    equation588CandidateRawLineEquivOfPieceIso_identity,
    equation588PushoutLineEquivOfPieceIso_mk]
  rfl

@[simp] theorem equation588CandidateRawLineEquivOfPieceIso_symm_pieceLine
    (piece : PositiveCumulantLayerIndex ell.1)
    (line : (target.pieces piece).1.data.incidence.Line) :
    (equation588CandidateRawLineEquivOfPieceIso
        source target pieceIso hcompatible).symm
        (equation588PieceLineToCandidateRaw target piece line) =
      equation588PieceLineToCandidateRaw source piece
        ((pieceIso piece).incidenceIso.lineEquiv.symm line) := by
  apply (equation588CandidateRawLineEquivOfPieceIso
    source target pieceIso hcompatible).injective
  rw [Equiv.apply_symm_apply,
    equation588CandidateRawLineEquivOfPieceIso_pieceLine, Equiv.apply_symm_apply]

end

end Boltzmann.HardSphere
