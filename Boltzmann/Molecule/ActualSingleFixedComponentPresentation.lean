module

public import Boltzmann.Molecule.ActualSingleAtomComponentBottomShape
public import Boltzmann.Molecule.ActualSingleAtomComponentTopShape
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation
public import Boltzmann.Molecule.Definition73AtomLinearization

/-!
# The original single fixed port of an actual whole-{3} component


Locked Definition8.11(2), printed71, and Proposition9.1(2), equations
(9.5)/(9.10)--(9.13), printed75--77. The SAME canonical complete component
has the literal whole-{3} predicate. Its singleton atom count is derived,
not supplied. Degree plus the original fixed-port cardinality is four,
so precisely one actual port is fixed. Nonempty-end arity then identifies
the complete original fixed-edge carrier with this port's edge.

The public original-port presentation provider places that port in slot0
on ITS original side, using only a simultaneous serial-branch swap. The
result explicitly separates the top and bottom possibilities; it does
not assert source symmetry or identify their conditional kernels. A
genuine family is constructed from inherited well-formedness and the
chosen presentation. Both original end carriers are derived from the
canonical singleton carrier theorems, without any no-empty premise.

No fixed port, atom count, side, family, fixed shape, bottom/top shape,
kind, fullness, acyclicity, source measure or integrability is supplied.
Unselected source components, including isolated empty edges, remain
untouched. This is a structural premise-removal theorem, not an angular
formula, norm estimate, physical Delta identification or whole P9.1 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedComponentPresentation

open Classical

noncomputable section

/-- The literal whole-{3} predicate derives the sole original fixed port,
anchors it in slot0 on its actual side, and supplies both full end carriers. -/
theorem exists_original_single_fixed_family_and_carriers
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData source wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData source wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData source wellFormed {component}
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        target.incidence.edgeForm (target.incidence.portEdge port) = .nonemptyEnd .fixed ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  obtain ⟨chosen, allAtoms, degree⟩ := shape
  have cardinal : Fintype.card target.incidence.Atom = 1 := by
    rw [← Finset.card_univ, allAtoms, Finset.card_singleton]
  have one : target.incidence.atomCount = 1 := by
    simpa only [Identity.card] using cardinal
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  have actualDegree : target.incidence.pieceDegree Finset.univ Finset.univ atom = 3 := by
    simpa only [onlyAtom chosen] using degree
  have balance := target.incidence.pieceDegree_add_card_fixedPiecePortsAt
    targetWellFormed.atomsHaveTwoTopPorts targetWellFormed.atomsHaveTwoBottomPorts
    Finset.univ Finset.univ atom
  have fixedCard :
      (target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 1 := by
    omega
  obtain ⟨port, singleton⟩ := Finset.card_eq_one.mp fixedCard
  have whole (other : target.incidence.Port) :
      other ∈ target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        target.incidence.portAtom other = atom ∧
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed := by
    rw [target.incidence.mem_fixedPiecePortsAt,
      target.incidence.piecePortForm_of_inside (target.incidence.segmentIntact_univ _)
        (target.incidence.segmentIntact_univ _)]
  have member : port ∈ target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom := by
    rw [singleton]
    exact Finset.mem_singleton_self port
  obtain ⟨atAtom, fixedForm⟩ := (whole port).mp member
  have uniqueFixed (other : target.incidence.Port) :
      target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
        other = port := by
    constructor
    · intro fixed
      have belongs := (whole other).mpr ⟨onlyAtom _, fixed⟩
      rw [singleton] at belongs
      exact Finset.mem_singleton.mp belongs
    · intro equal
      simpa only [equal] using fixedForm
  have fixedCarrier (edge : target.incidence.Edge) :
      edge ∈ target.incidence.fixedEndEdges ↔ edge = target.incidence.portEdge port := by
    constructor
    · intro fixed
      have form := (target.incidence.mem_fixedEndEdges edge).mp fixed
      have arity := targetWellFormed.linePathWellFormed.nonemptyEndArity edge .fixed form
      obtain ⟨other, belongs⟩ := Finset.card_pos.mp
        (by omega : 0 < (target.incidence.portsOfEdge edge).card)
      have edgeRead := (target.incidence.mem_portsOfEdge edge other).mp belongs
      have otherFixed :
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed := by
        rw [edgeRead]
        exact form
      exact edgeRead.symm.trans
        (congrArg target.incidence.portEdge ((uniqueFixed other).mp otherFixed))
    · intro equal
      exact (target.incidence.mem_fixedEndEdges edge).mpr (equal.symm ▸ fixedForm)
  obtain ⟨presentation, anchor⟩ := OriginalFixedPortPresentation.exists_presentation_at_port
    target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts
    atom port (target.incidence.portSide port) atAtom rfl 0
  let base : target.incidence.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts other).some
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily :=
    Function.update base atom presentation
  have atActual : presentations atom = presentation := Function.update_self atom presentation base
  have anchored :
      (if target.incidence.portSide port = .bottom then (presentations atom).bottomPortAtSlot 0
        else (presentations atom).topPortAtSlot 0) = port := by
    rw [atActual]
    exact anchor
  refine ⟨one, port, presentations, atAtom, fixedForm, uniqueFixed, ?_, ?_, ?_⟩
  · cases side : target.incidence.portSide port with
    | top =>
        have read : (presentations atom).topPortAtSlot 0 = port := by
          simpa only [side, reduceCtorEq, ite_false] using anchored
        have edgeRead : (presentations atom).topEdgeAtSlot 0 = target.incidence.portEdge port :=
          congrArg target.incidence.portEdge read
        refine Or.inl ⟨rfl, read, ?_⟩
        intro edge
        change edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0
        simpa only [edgeRead] using fixedCarrier edge
    | bottom =>
        have read : (presentations atom).bottomPortAtSlot 0 = port := by
          simpa only [side, ite_true] using anchored
        have edgeRead : (presentations atom).bottomEdgeAtSlot 0 = target.incidence.portEdge port :=
          congrArg target.incidence.portEdge read
        refine Or.inr ⟨rfl, read, ?_⟩
        intro edge
        change edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).bottomEdgeAtSlot 0
        simpa only [edgeRead] using fixedCarrier edge
  · intro edge
    exact ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
      source wellFormed component one atom (presentations atom) edge
  · intro edge
    exact ActualSingleAtomComponentTopShape.canonical_singleton_top_shape
      source wellFormed component one atom (presentations atom) edge

end

end Boltzmann.Molecule.ActualSingleFixedComponentPresentation
