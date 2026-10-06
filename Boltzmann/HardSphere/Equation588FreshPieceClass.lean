module

public import Boltzmann.HardSphere.Equation588CoherentLabelFreshening
public import Boltzmann.HardSphere.ExactDefinition57AtRootClasses

/-!
# Coherent freshening preserves each actual source quotient class

Source: Definition 3.3, printed page 26, and the individual source classes
in equation (5.87), printed page 57, of the locked arXiv:2408.07818v3 paper.

The existing freshening retains the complete raw data of each piece and
all its current-root labels. The explicit Definition-3.3 isomorphism below
therefore has literally identity structural data and gives equality of the
actual arbitrary-root Definition-5.11 classes. The required-label kernel
remains explicit. This is not invariance of arbitrary previous-interface
labels on a coarse source class or equality of merged candidate classes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Freshening gives a Definition-3.3 isomorphism of each individual
source piece: all raw data remain identical, and every root line retains
its literal label. Only the required-label kernel is supplied. -/
def equation588FreshPieceIsoOriginal
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1) :
    LabeledMoleculeIso (equation588FreshPiece sequence hkernel piece)
      (sequence.pieces piece).1 where
  dataIso := MoleculeDataIso.refl (sequence.pieces piece).1.data
  rootLabel_map line hroot :=
    (equation588FreshPieceLabeling_apply_root sequence hkernel piece line hroot).symm

/-- The structural part of the piece isomorphism is the literal identity,
not a cardinality-based replacement of any molecule carrier. -/
@[simp] theorem equation588FreshPieceIsoOriginal_dataIso
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (equation588FreshPieceIsoOriginal sequence hkernel piece).dataIso =
      MoleculeDataIso.refl (sequence.pieces piece).1.data := rfl

/-- The exact arbitrary-root Definition-5.11 class of a freshened piece
equals the original class through the actual piece isomorphism. -/
theorem equation588FreshPiece_definition511FAtRootClass_eq
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1) :
    definition511FAtRootClass
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
        piece.1 (sequence.roots (equation587CurrentRootIndex piece))
        ⟨equation588FreshPiece sequence hkernel piece,
          equation588FreshPiece_isFRepresentativeAtRoot sequence hkernel piece⟩ =
      definition511FAtRootClass
        (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
        piece.1 (sequence.roots (equation587CurrentRootIndex piece))
        (sequence.pieces piece) :=
  (definition511FAtRootClass_eq_iff _ _ _ _ _).mpr
    ⟨equation588FreshPieceIsoOriginal sequence hkernel piece⟩

/-- Every selected source class survives coherent freshening. This is a
piecewise class equality only: it asserts no quotient coherence for the
merged candidate and no pointwise preservation of arbitrary non-root
interface labels on other representatives of the source classes. -/
theorem equation588FreshSequence_pieceClass_eq
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (hkernel : Equation588RequiredLabelKernelExact sequence)
    (piece : PositiveCumulantLayerIndex ell.1) :
    (equation588FreshSequence sequence hkernel).pieceClass piece =
      sequence.pieceClass piece :=
  equation588FreshPiece_definition511FAtRootClass_eq sequence hkernel piece

end

end Boltzmann.HardSphere
