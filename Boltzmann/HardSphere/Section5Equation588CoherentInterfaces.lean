module

public import Boltzmann.HardSphere.Section5Equation588TerminalAnchoring
public import Boltzmann.HardSphere.Equation588PiecewiseCandidateMoleculeIso

/-!
# Genuine coherent interfaces for the equation-(5.88) native merge

Source: Definition 3.3 and Remark 3.4, printed pages 26--27, and the
unlabeled-piece convention and merge immediately preceding (5.88), pages
57--58, arXiv:2408.07818v3. The relation is defined by actual per-piece
data isomorphisms and adjacency squares, with exactly the terminal root
labels fixed. It is not defined by equality of candidate images. The
native global isomorphism is a theorem. This is a structural interface;
identification with the literal weighted paper summation remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- An isomorphism of the actual unlabeled layer pieces and their adjacent
interfaces. Only the terminal roots carry externally fixed labels. This
does not identify source objects by their glued outputs. -/
structure CoherentIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H) where
  pieceIso : ∀ piece : PositiveCumulantLayerIndex ell.1,
    MoleculeDataIso (source.pieces piece).1.data (target.pieces piece).1.data
  compatible : Equation588PiecewiseInterfaceCompatible source target pieceIso
  terminalRootLabel : ∀ line :
      (source.pieces (equation587TerminalPositiveLayer ell)).1.data.incidence.Line,
    (source.pieces (equation587TerminalPositiveLayer ell)).1.data.layers.IsRootLine line →
      (target.pieces (equation587TerminalPositiveLayer ell)).1.labels
        ((pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv line) =
      (source.pieces (equation587TerminalPositiveLayer ell)).1.labels line

namespace CoherentIso

/-- Identity on every actual piece and interface. -/
def refl (source : Equation587ExactRegularRepresentativeSequence parameters ell H) :
    CoherentIso source source where
  pieceIso piece := MoleculeDataIso.refl (source.pieces piece).1.data
  compatible _ _ _ _ := rfl
  terminalRootLabel _ _ := rfl

/-- Invert the actual piece maps; the reverse interface square is derived
from the supplied forward square and the exact root-line equivalence. -/
def symm {source target : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (iso : CoherentIso source target) : CoherentIso target source where
  pieceIso piece := (iso.pieceIso piece).symm
  compatible current next adjacent line := by
    let sourceRoot := (iso.pieceIso current).rootLineEquiv.symm line
    have rootBack : (iso.pieceIso current).rootLineEquiv sourceRoot = line :=
      (iso.pieceIso current).rootLineEquiv.apply_symm_apply line
    have square := iso.compatible current next adjacent sourceRoot
    rw [rootBack] at square
    apply (iso.pieceIso next).incidenceIso.lineEquiv.injective
    change (iso.pieceIso next).incidenceIso.lineEquiv
      ((iso.pieceIso next).incidenceIso.lineEquiv.symm
        (target.interfaceLineEquiv current next adjacent line).1) =
      (iso.pieceIso next).incidenceIso.lineEquiv
        (source.interfaceLineEquiv current next adjacent sourceRoot).1
    rw [Equiv.apply_symm_apply]
    exact square.symm
  terminalRootLabel line root := by
    let sourceRoot := (iso.pieceIso (equation587TerminalPositiveLayer ell)).rootLineEquiv.symm
      ⟨line, root⟩
    have label := iso.terminalRootLabel sourceRoot.1 sourceRoot.2
    have mapped : (iso.pieceIso (equation587TerminalPositiveLayer ell)).incidenceIso.lineEquiv
        sourceRoot.1 = line :=
      congrArg Subtype.val
        ((iso.pieceIso (equation587TerminalPositiveLayer ell)).rootLineEquiv.apply_symm_apply
          ⟨line, root⟩)
    rw [mapped] at label
    exact label.symm

/-- Compose the actual interface squares, keeping only the terminal root
labels fixed. Intermediate root names may change coherently. -/
def trans {source middle target : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (left : CoherentIso source middle) (right : CoherentIso middle target) :
    CoherentIso source target where
  pieceIso piece := (left.pieceIso piece).trans (right.pieceIso piece)
  compatible current next adjacent line := by
    change (right.pieceIso next).incidenceIso.lineEquiv
      ((left.pieceIso next).incidenceIso.lineEquiv
        (source.interfaceLineEquiv current next adjacent line).1) =
      (target.interfaceLineEquiv current next adjacent
        ((right.pieceIso current).rootLineEquiv
          ((left.pieceIso current).rootLineEquiv line))).1
    rw [left.compatible current next adjacent line]
    exact right.compatible current next adjacent ((left.pieceIso current).rootLineEquiv line)
  terminalRootLabel line root := by
    exact (right.terminalRootLabel _
      (((left.pieceIso (equation587TerminalPositiveLayer ell)).isRootLine_iff line).mpr root)).trans
        (left.terminalRootLabel line root)

/-- Coherent source isomorphisms give root-label isomorphisms of the actual
terminal-anchored candidates, with no label-kernel premise. -/
def candidateIso {source target : Equation587ExactRegularRepresentativeSequence parameters ell H}
    (iso : CoherentIso source target) : LabeledMoleculeIso (candidate source) (candidate target) where
  dataIso := equation588CandidateMoleculeDataIsoOfPieceIso source target iso.pieceIso iso.compatible
  rootLabel_map line root := by
    obtain ⟨terminalRoot, rootName⟩ :=
      (equation588TerminalRootLineEquivCandidateRootLines source).surjective
        ⟨line, ((equation588CandidateLayerData source).mem_rootLines line).mpr root⟩
    have lineName : equation588PieceLineToCandidateRaw source
        (equation587TerminalPositiveLayer ell) terminalRoot.1 = line :=
      congrArg Subtype.val rootName
    change candidateLineLabeling target
      (equation588CandidateRawLineEquivOfPieceIso source target iso.pieceIso iso.compatible line) =
        candidateLineLabeling source line
    rw [← lineName, equation588CandidateRawLineEquivOfPieceIso_pieceLine]
    simp only [equation588PieceLineToCandidateRaw, candidateLineLabeling_terminal]
    exact iso.terminalRootLabel terminalRoot.1 terminalRoot.2

end CoherentIso

/-- The exact equivalence relation is defined on pieces and their literal
adjacent interface maps, independently of candidate construction. -/
def coherentSetoid : Setoid (Equation587ExactRegularRepresentativeSequence parameters ell H) where
  r source target := Nonempty (CoherentIso source target)
  iseqv := ⟨fun source => ⟨CoherentIso.refl source⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

end
end Boltzmann.HardSphere.Section5Equation588
