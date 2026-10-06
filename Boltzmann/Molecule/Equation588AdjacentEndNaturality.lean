module

public import Boltzmann.Molecule.Equation588AdjacentInterfaceNaturality

/-!
# Exact adjacent-end naturality

Source: the actual bottom/top-end and line bijections in Definitions
3.1(2) and 3.6(1), printed pages 26--27; and the same-label end merge
between (5.87) and (5.88), with Figure 11, printed pages 57--58, of the
locked arXiv:2408.07818v3 paper.

The root-top-end equivalence restricts the actual raw top-end map using
exact root-state transport. The incoming-bottom-end equivalence restricts
the actual bottom-end map using source H coverage and the explicit
supported incoming-label law. Both exact edge identities and line owners
are retained, including empty ends. The line/end conversions commute.

The entire adjacent top-end/bottom-end matching square commutes. Its proof
recovers the actual target bottom end through the full bottom-end/line
bijection, not label equality or support alone. Physical-label isomorphisms
supply the supported label law in the displayed corollary.

No full candidate gluing isomorphism, arbitrary source-class independence,
reverse coverage, enumeration, or complete (5.88) identity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace MoleculeDataIso

def rootTopEndEquiv {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) :
    RootTopEnd source ≃ RootTopEnd target :=
  Equiv.subtypeEquiv iso.incidenceIso.topEndEquiv fun endEdge => by
    rw [RawIncidenceIso.coe_topEndEquiv, iso.incidenceIso.lineOfEdge_map]
    exact (iso.isRootLine_iff _).symm

@[simp] theorem rootTopEndEquiv_val {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (endEdge : RootTopEnd source) :
    (iso.rootTopEndEquiv endEdge).1 = iso.incidenceIso.topEndEquiv endEdge.1 := rfl

@[simp] theorem rootTopEndEquiv_owner {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (endEdge : RootTopEnd source) :
    target.data.incidence.lineOfEdge (iso.rootTopEndEquiv endEdge).1.1 =
      iso.incidenceIso.lineEquiv (source.data.incidence.lineOfEdge endEdge.1.1) := by
  exact iso.incidenceIso.lineOfEdge_map endEdge.1.1

theorem rootTopEndEquiv_rootLineEquivRootTopEnd {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (line : RootLine source.data.layers) :
    iso.rootTopEndEquiv (rootLineEquivRootTopEnd source line) =
      rootLineEquivRootTopEnd target (iso.rootLineEquiv line) := by
  apply Subtype.ext
  exact (iso.incidenceIso.topEndOf_map source.wellFormed.lineEndWellFormed line.1).symm

def linesLabeledByBottomEndEquiv {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (H : Finset ℕ)
    (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line, source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line) :
    LinesLabeledByBottomEnd source H ≃ LinesLabeledByBottomEnd target H :=
  Equiv.subtypeEquiv iso.incidenceIso.bottomEndEquiv fun endEdge => by
    rw [RawIncidenceIso.coe_bottomEndEquiv, iso.incidenceIso.lineOfEdge_map]
    exact (LineLabeling.linesLabeledBy_map_mem_iff_of_labelPreservingOn
      iso H hsource hlabels _).symm

@[simp] theorem linesLabeledByBottomEndEquiv_val {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (H : Finset ℕ)
    (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line, source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line)
    (endEdge : LinesLabeledByBottomEnd source H) :
    (iso.linesLabeledByBottomEndEquiv H hsource hlabels endEdge).1 =
      iso.incidenceIso.bottomEndEquiv endEdge.1 := rfl

@[simp] theorem linesLabeledByBottomEndEquiv_owner {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (H : Finset ℕ)
    (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line, source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line)
    (endEdge : LinesLabeledByBottomEnd source H) :
    target.data.incidence.lineOfEdge
        (iso.linesLabeledByBottomEndEquiv H hsource hlabels endEdge).1.1 =
      iso.incidenceIso.lineEquiv (source.data.incidence.lineOfEdge endEdge.1.1) :=
  iso.incidenceIso.lineOfEdge_map endEdge.1.1

theorem linesLabeledByBottomEndEquiv_linesLabeledByEquivBottomEnd
    {source target : LabeledMolecule}
    (iso : MoleculeDataIso source.data target.data) (H : Finset ℕ)
    (hsource : H ⊆ source.labels.labelSet)
    (hlabels : ∀ line, source.labels line ∈ H →
      target.labels (iso.incidenceIso.lineEquiv line) = source.labels line)
    (line : {line : source.data.incidence.Line //
      line ∈ source.labels.linesLabeledBy H}) :
    iso.linesLabeledByBottomEndEquiv H hsource hlabels
        (linesLabeledByEquivBottomEnd source H line) =
      linesLabeledByEquivBottomEnd target H
        (LineLabeling.linesLabeledByLineEquivOfLabelPreservingOn iso H hsource hlabels line) := by
  apply Subtype.ext
  exact (iso.incidenceIso.bottomEndOf_map source.wellFormed.lineEndWellFormed line.1).symm

end MoleculeDataIso

theorem adjacentInterfaceEndEquiv_natural
    {left right leftTarget rightTarget : LabeledMolecule}
    (leftIso : LabeledMoleculeIso left leftTarget)
    (rightIso : MoleculeDataIso right.data rightTarget.data) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (hleftTarget : leftTarget.labels.rootLabelSet leftTarget.data.layers = H)
    (hrightTarget : H ⊆ rightTarget.labels.labelSet)
    (hlabels : ∀ line, right.labels line ∈ H →
      rightTarget.labels (rightIso.incidenceIso.lineEquiv line) = right.labels line)
    (endEdge : RootTopEnd left) :
    rightIso.linesLabeledByBottomEndEquiv H hright hlabels
        (adjacentInterfaceEndEquiv left right H hleft hright endEdge) =
      adjacentInterfaceEndEquiv leftTarget rightTarget H hleftTarget hrightTarget
        (leftIso.dataIso.rootTopEndEquiv endEdge) := by
  apply Subtype.ext
  apply rightTarget.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change rightTarget.data.incidence.lineOfEdge
      (rightIso.linesLabeledByBottomEndEquiv H hright hlabels
        (adjacentInterfaceEndEquiv left right H hleft hright endEdge)).1.1 =
    rightTarget.data.incidence.lineOfEdge
      (adjacentInterfaceEndEquiv leftTarget rightTarget H hleftTarget hrightTarget
        (leftIso.dataIso.rootTopEndEquiv endEdge)).1.1
  rw [MoleculeDataIso.linesLabeledByBottomEndEquiv_owner,
    adjacentInterfaceEndEquiv_owner, adjacentInterfaceEndEquiv_owner]
  have rootMap :
      (⟨leftTarget.data.incidence.lineOfEdge (leftIso.dataIso.rootTopEndEquiv endEdge).1.1,
        (leftIso.dataIso.rootTopEndEquiv endEdge).2⟩ : RootLine leftTarget.data.layers) =
      leftIso.dataIso.rootLineEquiv
        ⟨left.data.incidence.lineOfEdge endEdge.1.1, endEdge.2⟩ :=
    Subtype.ext (leftIso.dataIso.rootTopEndEquiv_owner endEdge)
  rw [rootMap]
  exact LineLabeling.adjacentInterfaceLineEquiv_natural
    leftIso rightIso H hleft hright hleftTarget hrightTarget hlabels
    ⟨left.data.incidence.lineOfEdge endEdge.1.1, endEdge.2⟩

theorem adjacentInterfaceEndEquiv_natural_of_physicalIso
    {left right leftTarget rightTarget : LabeledMolecule}
    (leftIso : PhysicalLabeledMoleculeIso left leftTarget)
    (rightIso : PhysicalLabeledMoleculeIso right rightTarget) (H : Finset ℕ)
    (hleft : left.labels.rootLabelSet left.data.layers = H)
    (hright : H ⊆ right.labels.labelSet)
    (hleftTarget : leftTarget.labels.rootLabelSet leftTarget.data.layers = H)
    (hrightTarget : H ⊆ rightTarget.labels.labelSet)
    (endEdge : RootTopEnd left) :
    rightIso.dataIso.linesLabeledByBottomEndEquiv H hright
        (fun line _belongs => rightIso.label_map line)
        (adjacentInterfaceEndEquiv left right H hleft hright endEdge) =
      adjacentInterfaceEndEquiv leftTarget rightTarget H hleftTarget hrightTarget
        (leftIso.dataIso.rootTopEndEquiv endEdge) :=
  adjacentInterfaceEndEquiv_natural leftIso.toLabeledMoleculeIso rightIso.dataIso
    H hleft hright hleftTarget hrightTarget
    (fun line _belongs => rightIso.label_map line) endEdge

end

end Boltzmann.Molecule
