module

public import Boltzmann.Molecule.ComponentRestriction

/-!
# Exact target-isomorphism transport of component restrictions

The complete component restriction of Definition 5.14 can be represented by
any exactly isomorphic target molecule. This constructor composes every
carrier map, preserves all incidence and layer fields, and transports both
endpoint correspondences and the full initial-link endpoint pairs. The source
well-formedness proof and selected source components are unchanged. Target
well-formedness is supplied explicitly; it is not inferred from a weaker
incidence-only equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

variable {source target other : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-- Postcompose a complete component restriction with an exact target data
isomorphism. All five carrier maps, stored layers, endpoints and initial links
commute, without changing the retained source carrier or its well-formedness. -/
def mapTargetIso
    (realization : ComponentRestrictionRealization source target components)
    (iso : MoleculeDataIso target other)
    (otherWellFormed : other.WellFormed) :
    ComponentRestrictionRealization source other components where
  sourceWellFormed := realization.sourceWellFormed
  targetWellFormed := otherWellFormed
  atomEquiv := realization.atomEquiv.trans iso.incidenceIso.atomEquiv
  edgeEquiv := realization.edgeEquiv.trans iso.incidenceIso.edgeEquiv
  portEquiv := realization.portEquiv.trans iso.incidenceIso.portEquiv
  lineEquiv := realization.lineEquiv.trans iso.incidenceIso.lineEquiv
  linkEquiv := realization.linkEquiv.trans iso.incidenceIso.linkEquiv
  atomKind_map atom := (iso.incidenceIso.atomKind_map _).trans
    (realization.atomKind_map atom)
  edgeForm_map edge := (iso.incidenceIso.edgeForm_map _).trans
    (realization.edgeForm_map edge)
  portEdge_map port := (iso.incidenceIso.portEdge_map _).trans
    (congrArg iso.incidenceIso.edgeEquiv (realization.portEdge_map port))
  portAtom_map port := (iso.incidenceIso.portAtom_map _).trans
    (congrArg iso.incidenceIso.atomEquiv (realization.portAtom_map port))
  portSide_map port := (iso.incidenceIso.portSide_map _).trans
    (realization.portSide_map port)
  lineOfEdge_map edge := (iso.incidenceIso.lineOfEdge_map _).trans
    (congrArg iso.incidenceIso.lineEquiv (realization.lineOfEdge_map edge))
  bounds_eq := realization.bounds_eq.trans iso.bounds_eq
  atomLayer_map atom := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
    exact (iso.atomLayer_map _).trans (by
      simpa only [AtomLayer.val_cast] using
        congrArg Subtype.val (realization.atomLayer_map atom))
  startLayer_map line := by
    apply Subtype.ext
    simp only [AtomLayer.val_cast]
    exact (iso.startLayer_map _).trans (by
      simpa only [AtomLayer.val_cast] using
        congrArg Subtype.val (realization.startLayer_map line))
  finishLayer_map line := by
    apply FinishLayer.exactCode_injective
    simp only [FinishLayer.exactCode_cast]
    exact (iso.finishLayer_map _).trans (by
      simpa only [FinishLayer.exactCode_cast] using
        congrArg FinishLayer.exactCode (realization.finishLayer_map line))
  bottomEndEquiv := realization.bottomEndEquiv.trans iso.incidenceIso.bottomEndEquiv
  bottomEndEquiv_edge endEdge :=
    (iso.incidenceIso.coe_bottomEndEquiv _).trans
      (congrArg iso.incidenceIso.edgeEquiv (realization.bottomEndEquiv_edge endEdge))
  topEndEquiv := realization.topEndEquiv.trans iso.incidenceIso.topEndEquiv
  topEndEquiv_edge endEdge :=
    (iso.incidenceIso.coe_topEndEquiv _).trans
      (congrArg iso.incidenceIso.edgeEquiv (realization.topEndEquiv_edge endEdge))
  bottomEndOf_map line :=
    (iso.incidenceIso.bottomEndOf_map
      realization.targetWellFormed.lineEndWellFormed _).trans
      (congrArg iso.incidenceIso.bottomEndEquiv (realization.bottomEndOf_map line))
  topEndOf_map line :=
    (iso.incidenceIso.topEndOf_map
      realization.targetWellFormed.lineEndWellFormed _).trans
      (congrArg iso.incidenceIso.topEndEquiv (realization.topEndOf_map line))
  linkEnds_map link := by
    change other.links.linkEnds (iso.incidenceIso.linkEquiv (realization.linkEquiv link)) = _
    rw [iso.linkEnds_map, realization.linkEnds_map, Sym2.map_map]
    rfl

end Boltzmann.Molecule.ComponentRestrictionRealization
