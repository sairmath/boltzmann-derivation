module

public import Boltzmann.Molecule.DisjointUnion
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Naturality of canonical molecular disjoint unions

The canonical disjoint union uses additive `Fin` names rather than a literal
sum type.  This file proves that it is nevertheless functorial under complete
carrier renamings.  The induced equivalences decode a canonical name to its
left-or-right source, apply the corresponding summand equivalence, and encode
the result with the target canonical name.

The construction preserves every primitive incidence field.  Its bundled
versions additionally preserve layer data, initial-link endpoints, and every
physical particle-line label.  These are isomorphisms between specified
canonical disjoint unions; no claim is made that an arbitrary molecule is a
disjoint union.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace RawIncidenceIso

variable {leftSource rightSource leftTarget rightTarget : RawIncidence}

/-- The atom equivalence induced componentwise on canonical disjoint unions. -/
def disjointUnionAtomEquiv
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget) :
    (RawIncidence.disjointUnion leftSource rightSource).Atom ≃
      (RawIncidence.disjointUnion leftTarget rightTarget).Atom :=
  (RawIncidence.disjointUnionAtomEquiv leftSource rightSource).symm |>.trans
    ((Equiv.sumCongr leftIso.atomEquiv rightIso.atomEquiv).trans
      (RawIncidence.disjointUnionAtomEquiv leftTarget rightTarget))

/-- The edge equivalence induced componentwise on canonical disjoint unions. -/
def disjointUnionEdgeEquiv
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget) :
    (RawIncidence.disjointUnion leftSource rightSource).Edge ≃
      (RawIncidence.disjointUnion leftTarget rightTarget).Edge :=
  (RawIncidence.disjointUnionEdgeEquiv leftSource rightSource).symm |>.trans
    ((Equiv.sumCongr leftIso.edgeEquiv rightIso.edgeEquiv).trans
      (RawIncidence.disjointUnionEdgeEquiv leftTarget rightTarget))

/-- The port equivalence induced componentwise on canonical disjoint unions. -/
def disjointUnionPortEquiv
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget) :
    (RawIncidence.disjointUnion leftSource rightSource).Port ≃
      (RawIncidence.disjointUnion leftTarget rightTarget).Port :=
  (RawIncidence.disjointUnionPortEquiv leftSource rightSource).symm |>.trans
    ((Equiv.sumCongr leftIso.portEquiv rightIso.portEquiv).trans
      (RawIncidence.disjointUnionPortEquiv leftTarget rightTarget))

/-- The line equivalence induced componentwise on canonical disjoint unions. -/
def disjointUnionLineEquiv
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget) :
    (RawIncidence.disjointUnion leftSource rightSource).Line ≃
      (RawIncidence.disjointUnion leftTarget rightTarget).Line :=
  (RawIncidence.disjointUnionLineEquiv leftSource rightSource).symm |>.trans
    ((Equiv.sumCongr leftIso.lineEquiv rightIso.lineEquiv).trans
      (RawIncidence.disjointUnionLineEquiv leftTarget rightTarget))

/-- The initial-link equivalence induced componentwise on canonical disjoint
unions. -/
def disjointUnionLinkEquiv
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget) :
    (RawIncidence.disjointUnion leftSource rightSource).Link ≃
      (RawIncidence.disjointUnion leftTarget rightTarget).Link :=
  (RawIncidence.disjointUnionLinkEquiv leftSource rightSource).symm |>.trans
    ((Equiv.sumCongr leftIso.linkEquiv rightIso.linkEquiv).trans
      (RawIncidence.disjointUnionLinkEquiv leftTarget rightTarget))

@[simp] theorem disjointUnionAtomEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (atom : leftSource.Atom) :
    disjointUnionAtomEquiv leftIso rightIso
        (RawIncidence.inlAtom leftSource rightSource atom) =
      RawIncidence.inlAtom leftTarget rightTarget (leftIso.atomEquiv atom) := by
  simp [disjointUnionAtomEquiv, RawIncidence.inlAtom]

@[simp] theorem disjointUnionAtomEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (atom : rightSource.Atom) :
    disjointUnionAtomEquiv leftIso rightIso
        (RawIncidence.inrAtom leftSource rightSource atom) =
      RawIncidence.inrAtom leftTarget rightTarget (rightIso.atomEquiv atom) := by
  simp [disjointUnionAtomEquiv, RawIncidence.inrAtom]

@[simp] theorem disjointUnionEdgeEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (edge : leftSource.Edge) :
    disjointUnionEdgeEquiv leftIso rightIso
        (RawIncidence.inlEdge leftSource rightSource edge) =
      RawIncidence.inlEdge leftTarget rightTarget (leftIso.edgeEquiv edge) := by
  simp [disjointUnionEdgeEquiv, RawIncidence.inlEdge]

@[simp] theorem disjointUnionEdgeEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (edge : rightSource.Edge) :
    disjointUnionEdgeEquiv leftIso rightIso
        (RawIncidence.inrEdge leftSource rightSource edge) =
      RawIncidence.inrEdge leftTarget rightTarget (rightIso.edgeEquiv edge) := by
  simp [disjointUnionEdgeEquiv, RawIncidence.inrEdge]

@[simp] theorem disjointUnionPortEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (port : leftSource.Port) :
    disjointUnionPortEquiv leftIso rightIso
        (RawIncidence.inlPort leftSource rightSource port) =
      RawIncidence.inlPort leftTarget rightTarget (leftIso.portEquiv port) := by
  simp [disjointUnionPortEquiv, RawIncidence.inlPort]

@[simp] theorem disjointUnionPortEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (port : rightSource.Port) :
    disjointUnionPortEquiv leftIso rightIso
        (RawIncidence.inrPort leftSource rightSource port) =
      RawIncidence.inrPort leftTarget rightTarget (rightIso.portEquiv port) := by
  simp [disjointUnionPortEquiv, RawIncidence.inrPort]

@[simp] theorem disjointUnionLineEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (line : leftSource.Line) :
    disjointUnionLineEquiv leftIso rightIso
        (RawIncidence.inlLine leftSource rightSource line) =
      RawIncidence.inlLine leftTarget rightTarget (leftIso.lineEquiv line) := by
  simp [disjointUnionLineEquiv, RawIncidence.inlLine]

@[simp] theorem disjointUnionLineEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (line : rightSource.Line) :
    disjointUnionLineEquiv leftIso rightIso
        (RawIncidence.inrLine leftSource rightSource line) =
      RawIncidence.inrLine leftTarget rightTarget (rightIso.lineEquiv line) := by
  simp [disjointUnionLineEquiv, RawIncidence.inrLine]

@[simp] theorem disjointUnionLinkEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (link : leftSource.Link) :
    disjointUnionLinkEquiv leftIso rightIso
        (RawIncidence.inlLink leftSource rightSource link) =
      RawIncidence.inlLink leftTarget rightTarget (leftIso.linkEquiv link) := by
  simp [disjointUnionLinkEquiv, RawIncidence.inlLink]

@[simp] theorem disjointUnionLinkEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (link : rightSource.Link) :
    disjointUnionLinkEquiv leftIso rightIso
        (RawIncidence.inrLink leftSource rightSource link) =
      RawIncidence.inrLink leftTarget rightTarget (rightIso.linkEquiv link) := by
  simp [disjointUnionLinkEquiv, RawIncidence.inrLink]

/-- Complete raw-incidence naturality of the canonical disjoint union. -/
def disjointUnion
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget) :
    RawIncidenceIso
      (RawIncidence.disjointUnion leftSource rightSource)
      (RawIncidence.disjointUnion leftTarget rightTarget) where
  atomEquiv := disjointUnionAtomEquiv leftIso rightIso
  edgeEquiv := disjointUnionEdgeEquiv leftIso rightIso
  portEquiv := disjointUnionPortEquiv leftIso rightIso
  lineEquiv := disjointUnionLineEquiv leftIso rightIso
  linkEquiv := disjointUnionLinkEquiv leftIso rightIso
  atomKind_map atom := by
    apply RawIncidence.disjointUnion_atom_cases leftSource rightSource
      (fun atom =>
        (RawIncidence.disjointUnion leftTarget rightTarget).atomKind
            (disjointUnionAtomEquiv leftIso rightIso atom) =
          (RawIncidence.disjointUnion leftSource rightSource).atomKind atom)
    · intro source
      rw [disjointUnionAtomEquiv_inl,
        RawIncidence.disjointUnion_atomKind_inl,
        RawIncidence.disjointUnion_atomKind_inl]
      exact leftIso.atomKind_map source
    · intro source
      rw [disjointUnionAtomEquiv_inr,
        RawIncidence.disjointUnion_atomKind_inr,
        RawIncidence.disjointUnion_atomKind_inr]
      exact rightIso.atomKind_map source
  edgeForm_map edge := by
    apply RawIncidence.disjointUnion_edge_cases leftSource rightSource
      (fun edge =>
        (RawIncidence.disjointUnion leftTarget rightTarget).edgeForm
            (disjointUnionEdgeEquiv leftIso rightIso edge) =
          (RawIncidence.disjointUnion leftSource rightSource).edgeForm edge)
    · intro source
      rw [disjointUnionEdgeEquiv_inl,
        RawIncidence.disjointUnion_edgeForm_inl,
        RawIncidence.disjointUnion_edgeForm_inl]
      exact leftIso.edgeForm_map source
    · intro source
      rw [disjointUnionEdgeEquiv_inr,
        RawIncidence.disjointUnion_edgeForm_inr,
        RawIncidence.disjointUnion_edgeForm_inr]
      exact rightIso.edgeForm_map source
  portEdge_map port := by
    apply RawIncidence.disjointUnion_port_cases leftSource rightSource
      (fun port =>
        (RawIncidence.disjointUnion leftTarget rightTarget).portEdge
            (disjointUnionPortEquiv leftIso rightIso port) =
          disjointUnionEdgeEquiv leftIso rightIso
            ((RawIncidence.disjointUnion leftSource rightSource).portEdge port))
    · intro source
      rw [disjointUnionPortEquiv_inl,
        RawIncidence.disjointUnion_portEdge_inl,
        RawIncidence.disjointUnion_portEdge_inl,
        disjointUnionEdgeEquiv_inl, leftIso.portEdge_map]
    · intro source
      rw [disjointUnionPortEquiv_inr,
        RawIncidence.disjointUnion_portEdge_inr,
        RawIncidence.disjointUnion_portEdge_inr,
        disjointUnionEdgeEquiv_inr, rightIso.portEdge_map]
  portAtom_map port := by
    apply RawIncidence.disjointUnion_port_cases leftSource rightSource
      (fun port =>
        (RawIncidence.disjointUnion leftTarget rightTarget).portAtom
            (disjointUnionPortEquiv leftIso rightIso port) =
          disjointUnionAtomEquiv leftIso rightIso
            ((RawIncidence.disjointUnion leftSource rightSource).portAtom port))
    · intro source
      rw [disjointUnionPortEquiv_inl,
        RawIncidence.disjointUnion_portAtom_inl,
        RawIncidence.disjointUnion_portAtom_inl,
        disjointUnionAtomEquiv_inl, leftIso.portAtom_map]
    · intro source
      rw [disjointUnionPortEquiv_inr,
        RawIncidence.disjointUnion_portAtom_inr,
        RawIncidence.disjointUnion_portAtom_inr,
        disjointUnionAtomEquiv_inr, rightIso.portAtom_map]
  portSide_map port := by
    apply RawIncidence.disjointUnion_port_cases leftSource rightSource
      (fun port =>
        (RawIncidence.disjointUnion leftTarget rightTarget).portSide
            (disjointUnionPortEquiv leftIso rightIso port) =
          (RawIncidence.disjointUnion leftSource rightSource).portSide port)
    · intro source
      rw [disjointUnionPortEquiv_inl,
        RawIncidence.disjointUnion_portSide_inl,
        RawIncidence.disjointUnion_portSide_inl]
      exact leftIso.portSide_map source
    · intro source
      rw [disjointUnionPortEquiv_inr,
        RawIncidence.disjointUnion_portSide_inr,
        RawIncidence.disjointUnion_portSide_inr]
      exact rightIso.portSide_map source
  lineOfEdge_map edge := by
    apply RawIncidence.disjointUnion_edge_cases leftSource rightSource
      (fun edge =>
        (RawIncidence.disjointUnion leftTarget rightTarget).lineOfEdge
            (disjointUnionEdgeEquiv leftIso rightIso edge) =
          disjointUnionLineEquiv leftIso rightIso
            ((RawIncidence.disjointUnion leftSource rightSource).lineOfEdge edge))
    · intro source
      rw [disjointUnionEdgeEquiv_inl,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        disjointUnionLineEquiv_inl, leftIso.lineOfEdge_map]
    · intro source
      rw [disjointUnionEdgeEquiv_inr,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        disjointUnionLineEquiv_inr, rightIso.lineOfEdge_map]

@[simp] theorem disjointUnion_atomEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (atom : leftSource.Atom) :
    (disjointUnion leftIso rightIso).atomEquiv
        (RawIncidence.inlAtom leftSource rightSource atom) =
      RawIncidence.inlAtom leftTarget rightTarget (leftIso.atomEquiv atom) :=
  disjointUnionAtomEquiv_inl leftIso rightIso atom

@[simp] theorem disjointUnion_atomEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (atom : rightSource.Atom) :
    (disjointUnion leftIso rightIso).atomEquiv
        (RawIncidence.inrAtom leftSource rightSource atom) =
      RawIncidence.inrAtom leftTarget rightTarget (rightIso.atomEquiv atom) :=
  disjointUnionAtomEquiv_inr leftIso rightIso atom

@[simp] theorem disjointUnion_edgeEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (edge : leftSource.Edge) :
    (disjointUnion leftIso rightIso).edgeEquiv
        (RawIncidence.inlEdge leftSource rightSource edge) =
      RawIncidence.inlEdge leftTarget rightTarget (leftIso.edgeEquiv edge) :=
  disjointUnionEdgeEquiv_inl leftIso rightIso edge

@[simp] theorem disjointUnion_edgeEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (edge : rightSource.Edge) :
    (disjointUnion leftIso rightIso).edgeEquiv
        (RawIncidence.inrEdge leftSource rightSource edge) =
      RawIncidence.inrEdge leftTarget rightTarget (rightIso.edgeEquiv edge) :=
  disjointUnionEdgeEquiv_inr leftIso rightIso edge

@[simp] theorem disjointUnion_portEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (port : leftSource.Port) :
    (disjointUnion leftIso rightIso).portEquiv
        (RawIncidence.inlPort leftSource rightSource port) =
      RawIncidence.inlPort leftTarget rightTarget (leftIso.portEquiv port) :=
  disjointUnionPortEquiv_inl leftIso rightIso port

@[simp] theorem disjointUnion_portEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (port : rightSource.Port) :
    (disjointUnion leftIso rightIso).portEquiv
        (RawIncidence.inrPort leftSource rightSource port) =
      RawIncidence.inrPort leftTarget rightTarget (rightIso.portEquiv port) :=
  disjointUnionPortEquiv_inr leftIso rightIso port

@[simp] theorem disjointUnion_lineEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (line : leftSource.Line) :
    (disjointUnion leftIso rightIso).lineEquiv
        (RawIncidence.inlLine leftSource rightSource line) =
      RawIncidence.inlLine leftTarget rightTarget (leftIso.lineEquiv line) :=
  disjointUnionLineEquiv_inl leftIso rightIso line

@[simp] theorem disjointUnion_lineEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (line : rightSource.Line) :
    (disjointUnion leftIso rightIso).lineEquiv
        (RawIncidence.inrLine leftSource rightSource line) =
      RawIncidence.inrLine leftTarget rightTarget (rightIso.lineEquiv line) :=
  disjointUnionLineEquiv_inr leftIso rightIso line

@[simp] theorem disjointUnion_linkEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (link : leftSource.Link) :
    (disjointUnion leftIso rightIso).linkEquiv
        (RawIncidence.inlLink leftSource rightSource link) =
      RawIncidence.inlLink leftTarget rightTarget (leftIso.linkEquiv link) :=
  disjointUnionLinkEquiv_inl leftIso rightIso link

@[simp] theorem disjointUnion_linkEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (link : rightSource.Link) :
    (disjointUnion leftIso rightIso).linkEquiv
        (RawIncidence.inrLink leftSource rightSource link) =
      RawIncidence.inrLink leftTarget rightTarget (rightIso.linkEquiv link) :=
  disjointUnionLinkEquiv_inr leftIso rightIso link

@[simp] theorem disjointUnion_bottomEndEquiv_inl
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (endEdge : leftSource.BottomEnd) :
    (disjointUnion leftIso rightIso).bottomEndEquiv
        (RawIncidence.inlBottomEnd leftSource rightSource endEdge) =
      RawIncidence.inlBottomEnd leftTarget rightTarget
        (leftIso.bottomEndEquiv endEdge) := by
  apply Subtype.ext
  exact disjointUnionEdgeEquiv_inl leftIso rightIso endEdge.1

@[simp] theorem disjointUnion_bottomEndEquiv_inr
    (leftIso : RawIncidenceIso leftSource leftTarget)
    (rightIso : RawIncidenceIso rightSource rightTarget)
    (endEdge : rightSource.BottomEnd) :
    (disjointUnion leftIso rightIso).bottomEndEquiv
        (RawIncidence.inrBottomEnd leftSource rightSource endEdge) =
      RawIncidence.inrBottomEnd leftTarget rightTarget
        (rightIso.bottomEndEquiv endEdge) := by
  apply Subtype.ext
  exact disjointUnionEdgeEquiv_inr leftIso rightIso endEdge.1

/-- The disjoint-union construction preserves identity isomorphisms. -/
@[simp] theorem disjointUnion_refl
    (left right : RawIncidence) :
    disjointUnion (refl left) (refl right) =
      refl (RawIncidence.disjointUnion left right) := by
  apply RawIncidenceIso.ext
  · apply Equiv.ext
    intro atom
    apply RawIncidence.disjointUnion_atom_cases left right (fun atom =>
      (disjointUnion (refl left) (refl right)).atomEquiv atom =
        (refl (RawIncidence.disjointUnion left right)).atomEquiv atom)
    · intro source
      rw [disjointUnion_atomEquiv_inl, refl_atomEquiv_apply,
        refl_atomEquiv_apply]
    · intro source
      rw [disjointUnion_atomEquiv_inr, refl_atomEquiv_apply,
        refl_atomEquiv_apply]
  · apply Equiv.ext
    intro edge
    apply RawIncidence.disjointUnion_edge_cases left right (fun edge =>
      (disjointUnion (refl left) (refl right)).edgeEquiv edge =
        (refl (RawIncidence.disjointUnion left right)).edgeEquiv edge)
    · intro source
      rw [disjointUnion_edgeEquiv_inl, refl_edgeEquiv_apply,
        refl_edgeEquiv_apply]
    · intro source
      rw [disjointUnion_edgeEquiv_inr, refl_edgeEquiv_apply,
        refl_edgeEquiv_apply]
  · apply Equiv.ext
    intro port
    apply RawIncidence.disjointUnion_port_cases left right (fun port =>
      (disjointUnion (refl left) (refl right)).portEquiv port =
        (refl (RawIncidence.disjointUnion left right)).portEquiv port)
    · intro source
      rw [disjointUnion_portEquiv_inl, refl_portEquiv_apply,
        refl_portEquiv_apply]
    · intro source
      rw [disjointUnion_portEquiv_inr, refl_portEquiv_apply,
        refl_portEquiv_apply]
  · apply Equiv.ext
    intro line
    apply RawIncidence.disjointUnion_line_cases left right (fun line =>
      (disjointUnion (refl left) (refl right)).lineEquiv line =
        (refl (RawIncidence.disjointUnion left right)).lineEquiv line)
    · intro source
      rw [disjointUnion_lineEquiv_inl, refl_lineEquiv_apply,
        refl_lineEquiv_apply]
    · intro source
      rw [disjointUnion_lineEquiv_inr, refl_lineEquiv_apply,
        refl_lineEquiv_apply]
  · apply Equiv.ext
    intro link
    apply RawIncidence.disjointUnion_link_cases left right (fun link =>
      (disjointUnion (refl left) (refl right)).linkEquiv link =
        (refl (RawIncidence.disjointUnion left right)).linkEquiv link)
    · intro source
      rw [disjointUnion_linkEquiv_inl, refl_linkEquiv_apply,
        refl_linkEquiv_apply]
    · intro source
      rw [disjointUnion_linkEquiv_inr, refl_linkEquiv_apply,
        refl_linkEquiv_apply]

/-- The disjoint-union construction preserves composition of component
isomorphisms. -/
@[simp] theorem disjointUnion_trans
    {leftMiddle rightMiddle : RawIncidence}
    (leftFirst : RawIncidenceIso leftSource leftMiddle)
    (rightFirst : RawIncidenceIso rightSource rightMiddle)
    (leftSecond : RawIncidenceIso leftMiddle leftTarget)
    (rightSecond : RawIncidenceIso rightMiddle rightTarget) :
    (disjointUnion leftFirst rightFirst).trans
        (disjointUnion leftSecond rightSecond) =
      disjointUnion (leftFirst.trans leftSecond)
        (rightFirst.trans rightSecond) := by
  apply RawIncidenceIso.ext
  · apply Equiv.ext
    intro atom
    apply RawIncidence.disjointUnion_atom_cases leftSource rightSource (fun atom =>
      ((disjointUnion leftFirst rightFirst).trans
          (disjointUnion leftSecond rightSecond)).atomEquiv atom =
        (disjointUnion (leftFirst.trans leftSecond)
          (rightFirst.trans rightSecond)).atomEquiv atom)
    · intro source
      simp
    · intro source
      simp
  · apply Equiv.ext
    intro edge
    apply RawIncidence.disjointUnion_edge_cases leftSource rightSource (fun edge =>
      ((disjointUnion leftFirst rightFirst).trans
          (disjointUnion leftSecond rightSecond)).edgeEquiv edge =
        (disjointUnion (leftFirst.trans leftSecond)
          (rightFirst.trans rightSecond)).edgeEquiv edge)
    · intro source
      simp
    · intro source
      simp
  · apply Equiv.ext
    intro port
    apply RawIncidence.disjointUnion_port_cases leftSource rightSource (fun port =>
      ((disjointUnion leftFirst rightFirst).trans
          (disjointUnion leftSecond rightSecond)).portEquiv port =
        (disjointUnion (leftFirst.trans leftSecond)
          (rightFirst.trans rightSecond)).portEquiv port)
    · intro source
      simp
    · intro source
      simp
  · apply Equiv.ext
    intro line
    apply RawIncidence.disjointUnion_line_cases leftSource rightSource (fun line =>
      ((disjointUnion leftFirst rightFirst).trans
          (disjointUnion leftSecond rightSecond)).lineEquiv line =
        (disjointUnion (leftFirst.trans leftSecond)
          (rightFirst.trans rightSecond)).lineEquiv line)
    · intro source
      simp
    · intro source
      simp
  · apply Equiv.ext
    intro link
    apply RawIncidence.disjointUnion_link_cases leftSource rightSource (fun link =>
      ((disjointUnion leftFirst rightFirst).trans
          (disjointUnion leftSecond rightSecond)).linkEquiv link =
        (disjointUnion (leftFirst.trans leftSecond)
          (rightFirst.trans rightSecond)).linkEquiv link)
    · intro source
      simp
    · intro source
      simp

end RawIncidenceIso

namespace MoleculeDataIso

variable {leftSource rightSource leftTarget rightTarget : MoleculeData}

/-- Complete molecule-data naturality of the canonical disjoint union.

The two displayed bounds equalities specify the source and target unions.
No additional equality between proofs is required: equality proofs are
proof-irrelevant, while `leftIso.bounds_eq` supplies the exact equality of
the bounds stored by the two resulting unions. -/
def disjointUnion
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds) :
    MoleculeDataIso
      (MoleculeData.disjointUnionData leftSource rightSource sourceBoundsEq)
      (MoleculeData.disjointUnionData leftTarget rightTarget targetBoundsEq) where
  incidenceIso := RawIncidenceIso.disjointUnion
    leftIso.incidenceIso rightIso.incidenceIso
  bounds_eq := leftIso.bounds_eq
  atomLayer_map atom := by
    apply RawIncidence.disjointUnion_atom_cases
      leftSource.incidence rightSource.incidence
      (fun atom =>
        ((MoleculeData.disjointUnionData leftTarget rightTarget
            targetBoundsEq).layers.atomLayer
          ((RawIncidenceIso.disjointUnion leftIso.incidenceIso
              rightIso.incidenceIso).atomEquiv atom)).1 =
        ((MoleculeData.disjointUnionData leftSource rightSource
            sourceBoundsEq).layers.atomLayer atom).1)
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_atomEquiv_inl,
        MoleculeData.disjointUnionLayers_atomLayer_inl,
        MoleculeData.disjointUnionLayers_atomLayer_inl]
      exact leftIso.atomLayer_map source
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_atomEquiv_inr,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        AtomLayer.val_cast, AtomLayer.val_cast]
      exact rightIso.atomLayer_map source
  startLayer_map line := by
    apply RawIncidence.disjointUnion_line_cases
      leftSource.incidence rightSource.incidence
      (fun line =>
        ((MoleculeData.disjointUnionData leftTarget rightTarget
            targetBoundsEq).layers.startLayer
          ((RawIncidenceIso.disjointUnion leftIso.incidenceIso
              rightIso.incidenceIso).lineEquiv line)).1 =
        ((MoleculeData.disjointUnionData leftSource rightSource
            sourceBoundsEq).layers.startLayer line).1)
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_lineEquiv_inl,
        MoleculeData.disjointUnionLayers_startLayer_inl,
        MoleculeData.disjointUnionLayers_startLayer_inl]
      exact leftIso.startLayer_map source
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_lineEquiv_inr,
        MoleculeData.disjointUnionLayers_startLayer_inr,
        MoleculeData.disjointUnionLayers_startLayer_inr,
        AtomLayer.val_cast, AtomLayer.val_cast]
      exact rightIso.startLayer_map source
  finishLayer_map line := by
    apply RawIncidence.disjointUnion_line_cases
      leftSource.incidence rightSource.incidence
      (fun line =>
        FinishLayer.exactCode
            ((MoleculeData.disjointUnionData leftTarget rightTarget
              targetBoundsEq).layers.finishLayer
              ((RawIncidenceIso.disjointUnion leftIso.incidenceIso
                rightIso.incidenceIso).lineEquiv line)) =
          FinishLayer.exactCode
            ((MoleculeData.disjointUnionData leftSource rightSource
              sourceBoundsEq).layers.finishLayer line))
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_lineEquiv_inl,
        MoleculeData.disjointUnionLayers_finishLayer_inl,
        MoleculeData.disjointUnionLayers_finishLayer_inl]
      exact leftIso.finishLayer_map source
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_lineEquiv_inr,
        MoleculeData.disjointUnionLayers_finishLayer_inr,
        MoleculeData.disjointUnionLayers_finishLayer_inr]
      calc
        FinishLayer.exactCode
            (FinishLayer.cast targetBoundsEq.symm
              (rightTarget.layers.finishLayer
                (rightIso.incidenceIso.lineEquiv source))) =
            FinishLayer.exactCode
              (rightTarget.layers.finishLayer
                (rightIso.incidenceIso.lineEquiv source)) :=
          FinishLayer.exactCode_cast targetBoundsEq.symm _
        _ = FinishLayer.exactCode (rightSource.layers.finishLayer source) :=
          rightIso.finishLayer_map source
        _ = FinishLayer.exactCode
            (FinishLayer.cast sourceBoundsEq.symm
              (rightSource.layers.finishLayer source)) :=
          (FinishLayer.exactCode_cast sourceBoundsEq.symm _).symm
  linkEnds_map link := by
    apply RawIncidence.disjointUnion_link_cases
      leftSource.incidence rightSource.incidence
      (fun link =>
        (MoleculeData.disjointUnionData leftTarget rightTarget
            targetBoundsEq).links.linkEnds
              ((RawIncidenceIso.disjointUnion leftIso.incidenceIso
                rightIso.incidenceIso).linkEquiv link) =
          Sym2.map
            (RawIncidenceIso.disjointUnion leftIso.incidenceIso
              rightIso.incidenceIso).bottomEndEquiv
            ((MoleculeData.disjointUnionData leftSource rightSource
              sourceBoundsEq).links.linkEnds link))
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_linkEquiv_inl,
        MoleculeData.disjointUnionLinks_linkEnds_inl,
        MoleculeData.disjointUnionLinks_linkEnds_inl,
        leftIso.linkEnds_map]
      induction leftSource.links.linkEnds source using Sym2.inductionOn with
      | _ first second =>
          simp
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnion_linkEquiv_inr,
        MoleculeData.disjointUnionLinks_linkEnds_inr,
        MoleculeData.disjointUnionLinks_linkEnds_inr,
        rightIso.linkEnds_map]
      induction rightSource.links.linkEnds source using Sym2.inductionOn with
      | _ first second =>
          simp

@[simp] theorem disjointUnion_atomEquiv_inl
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (atom : leftSource.incidence.Atom) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.atomEquiv
        (RawIncidence.inlAtom leftSource.incidence rightSource.incidence atom) =
      RawIncidence.inlAtom leftTarget.incidence rightTarget.incidence
        (leftIso.incidenceIso.atomEquiv atom) :=
  RawIncidenceIso.disjointUnionAtomEquiv_inl
    leftIso.incidenceIso rightIso.incidenceIso atom

@[simp] theorem disjointUnion_atomEquiv_inr
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (atom : rightSource.incidence.Atom) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.atomEquiv
        (RawIncidence.inrAtom leftSource.incidence rightSource.incidence atom) =
      RawIncidence.inrAtom leftTarget.incidence rightTarget.incidence
        (rightIso.incidenceIso.atomEquiv atom) :=
  RawIncidenceIso.disjointUnionAtomEquiv_inr
    leftIso.incidenceIso rightIso.incidenceIso atom

@[simp] theorem disjointUnion_edgeEquiv_inl
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (edge : leftSource.incidence.Edge) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.edgeEquiv
        (RawIncidence.inlEdge leftSource.incidence rightSource.incidence edge) =
      RawIncidence.inlEdge leftTarget.incidence rightTarget.incidence
        (leftIso.incidenceIso.edgeEquiv edge) :=
  RawIncidenceIso.disjointUnionEdgeEquiv_inl
    leftIso.incidenceIso rightIso.incidenceIso edge

@[simp] theorem disjointUnion_edgeEquiv_inr
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (edge : rightSource.incidence.Edge) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.edgeEquiv
        (RawIncidence.inrEdge leftSource.incidence rightSource.incidence edge) =
      RawIncidence.inrEdge leftTarget.incidence rightTarget.incidence
        (rightIso.incidenceIso.edgeEquiv edge) :=
  RawIncidenceIso.disjointUnionEdgeEquiv_inr
    leftIso.incidenceIso rightIso.incidenceIso edge

@[simp] theorem disjointUnion_portEquiv_inl
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (port : leftSource.incidence.Port) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.portEquiv
        (RawIncidence.inlPort leftSource.incidence rightSource.incidence port) =
      RawIncidence.inlPort leftTarget.incidence rightTarget.incidence
        (leftIso.incidenceIso.portEquiv port) :=
  RawIncidenceIso.disjointUnionPortEquiv_inl
    leftIso.incidenceIso rightIso.incidenceIso port

@[simp] theorem disjointUnion_portEquiv_inr
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (port : rightSource.incidence.Port) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.portEquiv
        (RawIncidence.inrPort leftSource.incidence rightSource.incidence port) =
      RawIncidence.inrPort leftTarget.incidence rightTarget.incidence
        (rightIso.incidenceIso.portEquiv port) :=
  RawIncidenceIso.disjointUnionPortEquiv_inr
    leftIso.incidenceIso rightIso.incidenceIso port

@[simp] theorem disjointUnion_lineEquiv_inl
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (line : leftSource.incidence.Line) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.lineEquiv
        (RawIncidence.inlLine leftSource.incidence rightSource.incidence line) =
      RawIncidence.inlLine leftTarget.incidence rightTarget.incidence
        (leftIso.incidenceIso.lineEquiv line) :=
  RawIncidenceIso.disjointUnionLineEquiv_inl
    leftIso.incidenceIso rightIso.incidenceIso line

@[simp] theorem disjointUnion_lineEquiv_inr
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (line : rightSource.incidence.Line) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.lineEquiv
        (RawIncidence.inrLine leftSource.incidence rightSource.incidence line) =
      RawIncidence.inrLine leftTarget.incidence rightTarget.incidence
        (rightIso.incidenceIso.lineEquiv line) :=
  RawIncidenceIso.disjointUnionLineEquiv_inr
    leftIso.incidenceIso rightIso.incidenceIso line

@[simp] theorem disjointUnion_linkEquiv_inl
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (link : leftSource.incidence.Link) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.linkEquiv
        (RawIncidence.inlLink leftSource.incidence rightSource.incidence link) =
      RawIncidence.inlLink leftTarget.incidence rightTarget.incidence
        (leftIso.incidenceIso.linkEquiv link) :=
  RawIncidenceIso.disjointUnionLinkEquiv_inl
    leftIso.incidenceIso rightIso.incidenceIso link

@[simp] theorem disjointUnion_linkEquiv_inr
    (leftIso : MoleculeDataIso leftSource leftTarget)
    (rightIso : MoleculeDataIso rightSource rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds)
    (link : rightSource.incidence.Link) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq).incidenceIso.linkEquiv
        (RawIncidence.inrLink leftSource.incidence rightSource.incidence link) =
      RawIncidence.inrLink leftTarget.incidence rightTarget.incidence
        (rightIso.incidenceIso.linkEquiv link) :=
  RawIncidenceIso.disjointUnionLinkEquiv_inr
    leftIso.incidenceIso rightIso.incidenceIso link

/-- Bundled disjoint union preserves identity molecule-data isomorphisms. -/
@[simp] theorem disjointUnion_refl (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds) :
    disjointUnion (refl left) (refl right) boundsEq boundsEq =
      refl (MoleculeData.disjointUnionData left right boundsEq) := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.disjointUnion_refl left.incidence right.incidence

/-- Bundled disjoint union preserves composition of molecule-data
isomorphisms. -/
@[simp] theorem disjointUnion_trans
    {leftMiddle rightMiddle : MoleculeData}
    (leftFirst : MoleculeDataIso leftSource leftMiddle)
    (rightFirst : MoleculeDataIso rightSource rightMiddle)
    (leftSecond : MoleculeDataIso leftMiddle leftTarget)
    (rightSecond : MoleculeDataIso rightMiddle rightTarget)
    (sourceBoundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (middleBoundsEq : leftMiddle.layers.bounds = rightMiddle.layers.bounds)
    (targetBoundsEq : leftTarget.layers.bounds = rightTarget.layers.bounds) :
    (disjointUnion leftFirst rightFirst sourceBoundsEq middleBoundsEq).trans
        (disjointUnion leftSecond rightSecond middleBoundsEq targetBoundsEq) =
      disjointUnion (leftFirst.trans leftSecond)
        (rightFirst.trans rightSecond) sourceBoundsEq targetBoundsEq := by
  apply MoleculeDataIso.ext
  exact RawIncidenceIso.disjointUnion_trans
    leftFirst.incidenceIso rightFirst.incidenceIso
    leftSecond.incidenceIso rightSecond.incidenceIso

end MoleculeDataIso

namespace PhysicalLabeledMoleculeIso

variable {leftSource rightSource leftTarget rightTarget : LabeledMolecule}

/-- Disjointness of the two complete physical label images transports along
componentwise physical-label-preserving isomorphisms. -/
theorem disjoint_labelSets
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (hsource : Disjoint leftSource.labels.labelSet rightSource.labels.labelSet) :
    Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet := by
  rw [leftIso.labelSet_eq, rightIso.labelSet_eq]
  exact hsource

/-- Complete physical-label-preserving naturality of the canonical labeled
disjoint union. -/
def disjointUnion
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet) :
    PhysicalLabeledMoleculeIso
      (LabeledMolecule.disjointUnion leftSource rightSource
        sourceBoundsEq sourceDisjoint)
      (LabeledMolecule.disjointUnion leftTarget rightTarget
        targetBoundsEq targetDisjoint) where
  dataIso := MoleculeDataIso.disjointUnion leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq
  label_map line := by
    apply RawIncidence.disjointUnion_line_cases
      leftSource.data.incidence rightSource.data.incidence
      (fun line =>
        (LabeledMolecule.disjointUnion leftTarget rightTarget
            targetBoundsEq targetDisjoint).labels
          ((MoleculeDataIso.disjointUnion leftIso.dataIso rightIso.dataIso
            sourceBoundsEq targetBoundsEq).incidenceIso.lineEquiv line) =
        (LabeledMolecule.disjointUnion leftSource rightSource
          sourceBoundsEq sourceDisjoint).labels line)
    · intro source
      rw [MoleculeDataIso.disjointUnion_lineEquiv_inl,
        LabeledMolecule.disjointUnion_label_inl,
        LabeledMolecule.disjointUnion_label_inl]
      exact leftIso.label_map source
    · intro source
      rw [MoleculeDataIso.disjointUnion_lineEquiv_inr,
        LabeledMolecule.disjointUnion_label_inr,
        LabeledMolecule.disjointUnion_label_inr]
      exact rightIso.label_map source

/-- The labeled disjoint-union isomorphism whose target disjointness proof is
transported canonically from the source. -/
def disjointUnionOfSourceDisjoint
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet) :
    PhysicalLabeledMoleculeIso
      (LabeledMolecule.disjointUnion leftSource rightSource
        sourceBoundsEq sourceDisjoint)
      (LabeledMolecule.disjointUnion leftTarget rightTarget targetBoundsEq
        (disjoint_labelSets leftIso rightIso sourceDisjoint)) :=
  disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq sourceDisjoint
    (disjoint_labelSets leftIso rightIso sourceDisjoint)

section SummandComputations

variable
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet)

/-- The physical disjoint-union isomorphism stores exactly the induced
molecule-data isomorphism. -/
@[simp] theorem disjointUnion_dataIso :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
      sourceDisjoint targetDisjoint).dataIso =
      MoleculeDataIso.disjointUnion leftIso.dataIso rightIso.dataIso
        sourceBoundsEq targetBoundsEq :=
  rfl

@[simp] theorem disjointUnion_atomEquiv_inl
    (atom : leftSource.data.incidence.Atom) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.atomEquiv
      (RawIncidence.inlAtom leftSource.data.incidence
        rightSource.data.incidence atom) =
      RawIncidence.inlAtom leftTarget.data.incidence
        rightTarget.data.incidence (leftIso.dataIso.incidenceIso.atomEquiv atom) :=
  MoleculeDataIso.disjointUnion_atomEquiv_inl leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq atom

@[simp] theorem disjointUnion_atomEquiv_inr
    (atom : rightSource.data.incidence.Atom) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.atomEquiv
      (RawIncidence.inrAtom leftSource.data.incidence
        rightSource.data.incidence atom) =
      RawIncidence.inrAtom leftTarget.data.incidence
        rightTarget.data.incidence (rightIso.dataIso.incidenceIso.atomEquiv atom) :=
  MoleculeDataIso.disjointUnion_atomEquiv_inr leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq atom

@[simp] theorem disjointUnion_edgeEquiv_inl
    (edge : leftSource.data.incidence.Edge) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.edgeEquiv
      (RawIncidence.inlEdge leftSource.data.incidence
        rightSource.data.incidence edge) =
      RawIncidence.inlEdge leftTarget.data.incidence
        rightTarget.data.incidence (leftIso.dataIso.incidenceIso.edgeEquiv edge) :=
  MoleculeDataIso.disjointUnion_edgeEquiv_inl leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq edge

@[simp] theorem disjointUnion_edgeEquiv_inr
    (edge : rightSource.data.incidence.Edge) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.edgeEquiv
      (RawIncidence.inrEdge leftSource.data.incidence
        rightSource.data.incidence edge) =
      RawIncidence.inrEdge leftTarget.data.incidence
        rightTarget.data.incidence (rightIso.dataIso.incidenceIso.edgeEquiv edge) :=
  MoleculeDataIso.disjointUnion_edgeEquiv_inr leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq edge

@[simp] theorem disjointUnion_portEquiv_inl
    (port : leftSource.data.incidence.Port) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.portEquiv
      (RawIncidence.inlPort leftSource.data.incidence
        rightSource.data.incidence port) =
      RawIncidence.inlPort leftTarget.data.incidence
        rightTarget.data.incidence (leftIso.dataIso.incidenceIso.portEquiv port) :=
  MoleculeDataIso.disjointUnion_portEquiv_inl leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq port

@[simp] theorem disjointUnion_portEquiv_inr
    (port : rightSource.data.incidence.Port) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.portEquiv
      (RawIncidence.inrPort leftSource.data.incidence
        rightSource.data.incidence port) =
      RawIncidence.inrPort leftTarget.data.incidence
        rightTarget.data.incidence (rightIso.dataIso.incidenceIso.portEquiv port) :=
  MoleculeDataIso.disjointUnion_portEquiv_inr leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq port

@[simp] theorem disjointUnion_linkEquiv_inl
    (link : leftSource.data.incidence.Link) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.linkEquiv
      (RawIncidence.inlLink leftSource.data.incidence
        rightSource.data.incidence link) =
      RawIncidence.inlLink leftTarget.data.incidence
        rightTarget.data.incidence (leftIso.dataIso.incidenceIso.linkEquiv link) :=
  MoleculeDataIso.disjointUnion_linkEquiv_inl leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq link

@[simp] theorem disjointUnion_linkEquiv_inr
    (link : rightSource.data.incidence.Link) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.linkEquiv
      (RawIncidence.inrLink leftSource.data.incidence
        rightSource.data.incidence link) =
      RawIncidence.inrLink leftTarget.data.incidence
        rightTarget.data.incidence (rightIso.dataIso.incidenceIso.linkEquiv link) :=
  MoleculeDataIso.disjointUnion_linkEquiv_inr leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq link

end SummandComputations

@[simp] theorem disjointUnion_lineEquiv_inl
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet)
    (line : leftSource.data.incidence.Line) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.lineEquiv
      (RawIncidence.inlLine leftSource.data.incidence
        rightSource.data.incidence line) =
      RawIncidence.inlLine leftTarget.data.incidence
        rightTarget.data.incidence (leftIso.dataIso.incidenceIso.lineEquiv line) :=
  MoleculeDataIso.disjointUnion_lineEquiv_inl leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq line

@[simp] theorem disjointUnion_lineEquiv_inr
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet)
    (line : rightSource.data.incidence.Line) :
    (disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.lineEquiv
      (RawIncidence.inrLine leftSource.data.incidence
        rightSource.data.incidence line) =
      RawIncidence.inrLine leftTarget.data.incidence
        rightTarget.data.incidence (rightIso.dataIso.incidenceIso.lineEquiv line) :=
  MoleculeDataIso.disjointUnion_lineEquiv_inr leftIso.dataIso rightIso.dataIso
    sourceBoundsEq targetBoundsEq line

@[simp] theorem disjointUnion_label_map_inl
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet)
    (line : leftSource.data.incidence.Line) :
    (LabeledMolecule.disjointUnion leftTarget rightTarget
        targetBoundsEq targetDisjoint).labels
      ((disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.lineEquiv
        (RawIncidence.inlLine leftSource.data.incidence
          rightSource.data.incidence line)) =
      leftSource.labels line := by
  rw [disjointUnion_lineEquiv_inl,
    LabeledMolecule.disjointUnion_label_inl]
  exact leftIso.label_map line

@[simp] theorem disjointUnion_label_map_inr
    (leftIso : PhysicalLabeledMoleculeIso leftSource leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso rightSource rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet)
    (line : rightSource.data.incidence.Line) :
    (LabeledMolecule.disjointUnion leftTarget rightTarget
        targetBoundsEq targetDisjoint).labels
      ((disjointUnion leftIso rightIso sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint).dataIso.incidenceIso.lineEquiv
        (RawIncidence.inrLine leftSource.data.incidence
          rightSource.data.incidence line)) =
      rightSource.labels line := by
  rw [disjointUnion_lineEquiv_inr,
    LabeledMolecule.disjointUnion_label_inr]
  exact rightIso.label_map line

/-- Physical labeled disjoint union preserves identity isomorphisms. -/
@[simp] theorem disjointUnion_refl (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (hdisjoint : Disjoint left.labels.labelSet right.labels.labelSet) :
    disjointUnion (refl left) (refl right) boundsEq boundsEq
        hdisjoint hdisjoint =
      refl (LabeledMolecule.disjointUnion left right boundsEq hdisjoint) := by
  apply PhysicalLabeledMoleculeIso.ext
  exact MoleculeDataIso.disjointUnion_refl left.data right.data boundsEq

/-- Physical labeled disjoint union preserves composition of complete
physical-label-preserving isomorphisms. -/
@[simp] theorem disjointUnion_trans
    {leftMiddle rightMiddle : LabeledMolecule}
    (leftFirst : PhysicalLabeledMoleculeIso leftSource leftMiddle)
    (rightFirst : PhysicalLabeledMoleculeIso rightSource rightMiddle)
    (leftSecond : PhysicalLabeledMoleculeIso leftMiddle leftTarget)
    (rightSecond : PhysicalLabeledMoleculeIso rightMiddle rightTarget)
    (sourceBoundsEq :
      leftSource.data.layers.bounds = rightSource.data.layers.bounds)
    (middleBoundsEq :
      leftMiddle.data.layers.bounds = rightMiddle.data.layers.bounds)
    (targetBoundsEq :
      leftTarget.data.layers.bounds = rightTarget.data.layers.bounds)
    (sourceDisjoint :
      Disjoint leftSource.labels.labelSet rightSource.labels.labelSet)
    (middleDisjoint :
      Disjoint leftMiddle.labels.labelSet rightMiddle.labels.labelSet)
    (targetDisjoint :
      Disjoint leftTarget.labels.labelSet rightTarget.labels.labelSet) :
    (disjointUnion leftFirst rightFirst sourceBoundsEq middleBoundsEq
        sourceDisjoint middleDisjoint).trans
      (disjointUnion leftSecond rightSecond middleBoundsEq targetBoundsEq
        middleDisjoint targetDisjoint) =
      disjointUnion (leftFirst.trans leftSecond)
        (rightFirst.trans rightSecond) sourceBoundsEq targetBoundsEq
        sourceDisjoint targetDisjoint := by
  apply PhysicalLabeledMoleculeIso.ext
  exact MoleculeDataIso.disjointUnion_trans
    leftFirst.dataIso rightFirst.dataIso leftSecond.dataIso rightSecond.dataIso
    sourceBoundsEq middleBoundsEq targetBoundsEq

end PhysicalLabeledMoleculeIso

end

end Boltzmann.Molecule
