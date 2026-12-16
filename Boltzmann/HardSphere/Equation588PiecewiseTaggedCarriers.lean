module

public import Boltzmann.HardSphere.Equation588PiecewisePushoutEquiv
public import Boltzmann.HardSphere.Equation588CandidateRawIncidence

/-!
# Actual tagged incidence carriers under arbitrary piecewise isomorphisms

Source: all molecule incidence data in Definition 3.1, printed pages
25--26, and the source-piece merge before (5.88), printed pages 57--58,
of the locked arXiv:2408.07818v3 paper.

Each of the four dependent tagged carriers is transported by the actual
piece-local incidence equivalence, retaining the exact piece index. Both
constructor directions and all tagged kinds, port atoms, port edges, port
sides, edge forms, and line owners commute. No finite enumeration is
identified, and no edge or incidence is forgotten. The line-owner map is
the existing exact tagged-line equivalence, not a label-based relation.

Only the family of actual MoleculeDataIso maps is used. No interface
compatibility, label law, kernel, forest, or root-family equality is imposed.
This does not yet construct an isomorphism of merged raw incidence data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every tagged atom is carried by its actual local atom equivalence. -/
def equation588TaggedAtomEquivOfPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data) :
    Equation588TaggedAtom source ≃ Equation588TaggedAtom target :=
  Equiv.sigmaCongrRight fun k => (pieceIso k).incidenceIso.atomEquiv

@[simp] theorem equation588TaggedAtomEquivOfPieceIso_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (source.pieces piece).1.data.incidence.Atom) :
    equation588TaggedAtomEquivOfPieceIso source target pieceIso ⟨piece, atom⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.atomEquiv atom⟩ := rfl

@[simp] theorem equation588TaggedAtomEquivOfPieceIso_symm_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (atom : (target.pieces piece).1.data.incidence.Atom) :
    (equation588TaggedAtomEquivOfPieceIso source target pieceIso).symm
        ⟨piece, atom⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.atomEquiv.symm atom⟩ := rfl

/-- Every tagged port is carried by its actual local port equivalence. -/
def equation588TaggedPortEquivOfPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data) :
    Equation588TaggedPort source ≃ Equation588TaggedPort target :=
  Equiv.sigmaCongrRight fun k => (pieceIso k).incidenceIso.portEquiv

@[simp] theorem equation588TaggedPortEquivOfPieceIso_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (source.pieces piece).1.data.incidence.Port) :
    equation588TaggedPortEquivOfPieceIso source target pieceIso ⟨piece, port⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.portEquiv port⟩ := rfl

@[simp] theorem equation588TaggedPortEquivOfPieceIso_symm_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (port : (target.pieces piece).1.data.incidence.Port) :
    (equation588TaggedPortEquivOfPieceIso source target pieceIso).symm
        ⟨piece, port⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.portEquiv.symm port⟩ := rfl

/-- Every tagged link retains its actual local link identity. -/
def equation588TaggedLinkEquivOfPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data) :
    Equation588TaggedLink source ≃ Equation588TaggedLink target :=
  Equiv.sigmaCongrRight fun k => (pieceIso k).incidenceIso.linkEquiv

@[simp] theorem equation588TaggedLinkEquivOfPieceIso_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (link : (source.pieces piece).1.data.incidence.Link) :
    equation588TaggedLinkEquivOfPieceIso source target pieceIso ⟨piece, link⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.linkEquiv link⟩ := rfl

@[simp] theorem equation588TaggedLinkEquivOfPieceIso_symm_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (link : (target.pieces piece).1.data.incidence.Link) :
    (equation588TaggedLinkEquivOfPieceIso source target pieceIso).symm
        ⟨piece, link⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.linkEquiv.symm link⟩ := rfl

/-- Every tagged edge is carried by its actual local edge equivalence. -/
def equation588TaggedEdgeEquivOfPieceIso
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data) :
    Equation588TaggedEdge source ≃ Equation588TaggedEdge target :=
  Equiv.sigmaCongrRight fun k => (pieceIso k).incidenceIso.edgeEquiv

@[simp] theorem equation588TaggedEdgeEquivOfPieceIso_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : (source.pieces piece).1.data.incidence.Edge) :
    equation588TaggedEdgeEquivOfPieceIso source target pieceIso ⟨piece, edge⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.edgeEquiv edge⟩ := rfl

@[simp] theorem equation588TaggedEdgeEquivOfPieceIso_symm_mk
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (piece : PositiveCumulantLayerIndex ell.1)
    (edge : (target.pieces piece).1.data.incidence.Edge) :
    (equation588TaggedEdgeEquivOfPieceIso source target pieceIso).symm
        ⟨piece, edge⟩ =
      ⟨piece, (pieceIso piece).incidenceIso.edgeEquiv.symm edge⟩ := rfl

@[simp] theorem equation588TaggedAtomEquivOfPieceIso_kind
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (atom : Equation588TaggedAtom source) :
    equation588TaggedAtomKind target
        (equation588TaggedAtomEquivOfPieceIso source target pieceIso atom) =
      equation588TaggedAtomKind source atom :=
  (pieceIso atom.1).incidenceIso.atomKind_map atom.2

@[simp] theorem equation588TaggedPortEquivOfPieceIso_atom
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (port : Equation588TaggedPort source) :
    equation588TaggedPortAtom target
        (equation588TaggedPortEquivOfPieceIso source target pieceIso port) =
      equation588TaggedAtomEquivOfPieceIso source target pieceIso
        (equation588TaggedPortAtom source port) :=
  Sigma.ext rfl (heq_of_eq ((pieceIso port.1).incidenceIso.portAtom_map port.2))

@[simp] theorem equation588TaggedPortEquivOfPieceIso_edge
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (port : Equation588TaggedPort source) :
    equation588TaggedPortEdge target
        (equation588TaggedPortEquivOfPieceIso source target pieceIso port) =
      equation588TaggedEdgeEquivOfPieceIso source target pieceIso
        (equation588TaggedPortEdge source port) :=
  Sigma.ext rfl (heq_of_eq ((pieceIso port.1).incidenceIso.portEdge_map port.2))

@[simp] theorem equation588TaggedPortEquivOfPieceIso_side
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (port : Equation588TaggedPort source) :
    equation588TaggedPortSide target
        (equation588TaggedPortEquivOfPieceIso source target pieceIso port) =
      equation588TaggedPortSide source port :=
  (pieceIso port.1).incidenceIso.portSide_map port.2

@[simp] theorem equation588TaggedEdgeEquivOfPieceIso_form
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (edge : Equation588TaggedEdge source) :
    equation588TaggedEdgeForm target
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge) =
      equation588TaggedEdgeForm source edge :=
  (pieceIso edge.1).incidenceIso.edgeForm_map edge.2

@[simp] theorem equation588TaggedEdgeEquivOfPieceIso_owner
    (source target : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (pieceIso : ∀ k, MoleculeDataIso (source.pieces k).1.data (target.pieces k).1.data)
    (edge : Equation588TaggedEdge source) :
    equation588TaggedEdgeOwner target
        (equation588TaggedEdgeEquivOfPieceIso source target pieceIso edge) =
      equation588TaggedLineEquivOfPieceIso source target pieceIso
        (equation588TaggedEdgeOwner source edge) :=
  Sigma.ext rfl (heq_of_eq ((pieceIso edge.1).incidenceIso.lineOfEdge_map edge.2))

end

end Boltzmann.HardSphere
