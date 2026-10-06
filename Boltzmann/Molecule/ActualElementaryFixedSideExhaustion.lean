module

public import Boltzmann.Molecule.AtomBearingComponentNoEmpty
public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Definition73AtomLinearization

/-!
# Original fixed-side exhaustion of a singleton elementary component


Locked Remark8.7, printed70, Definition8.11(1), printed71, and
Proposition9.1(1), printed75--77. On the SAME canonical complete singleton
component, degree two supplies exactly two original fixed ports. Either
both lie on one side, in which case that side's two-port arity gives the
exact fixed-end/side-end equivalence, or there are actual fixed ports on
opposite sides. The elementary C clause excludes the latter for C, so its
kind is O. No fixed ports or side-case classification are supplied.

The actual scheduled atom witnesses that this complete source component
is atom-bearing. The existing no-empty component theorem applies only to
this target; other source components, including isolated empty edges, are
untouched. This matters because an empty edge is an end on BOTH sides but
is not fixed. No fullness, connectedness, no-empty, acyclicity or edge-count
premise is added. The bottom/top predicates and all ports/edges keep their
original identities. No presentation, source measure, symmetry, norm,
profile limit or physical Delta claim is introduced.

The mixed witnesses have exactly the literal atom/side/form properties
needed by the actual mixed component presentation theorem. This
classification uses only the existing public structural providers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualElementaryFixedSideExhaustion

open Classical

noncomputable section

private theorem fixed_iff_endOnSide_of_fixed_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (degree : M.pieceDegree Finset.univ Finset.univ atom = 2)
    (side : Side)
    (sameSide : ∀ port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom,
      M.portSide port = side)
    (edge : M.Edge) :
    edge ∈ M.fixedEndEdges ↔ M.IsEndOnSide side edge := by
  classical
  have whole (port : M.Port) :
      port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        M.portAtom port = atom ∧ M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
    rw [M.mem_fixedPiecePortsAt,
      M.piecePortForm_of_inside (M.segmentIntact_univ _) (M.segmentIntact_univ _)]
  have balance := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
    Finset.univ Finset.univ atom
  have fixedCard : (M.fixedPiecePortsAt Finset.univ Finset.univ atom).card = 2 := by
    omega
  have sideCard : (M.portsAtAtomOnSide atom side).card = 2 := by
    cases side with
    | top => exact M.card_topPortsAt top atom
    | bottom => exact M.card_bottomPortsAt bottom atom
  have exactPorts : M.fixedPiecePortsAt Finset.univ Finset.univ atom =
      M.portsAtAtomOnSide atom side := by
    apply Finset.eq_of_subset_of_card_le
    · intro port member
      exact (M.mem_portsAtAtomOnSide atom side port).mpr
        ⟨((whole port).mp member).1, sameSide port member⟩
    · omega
  constructor
  · intro fixed
    have form := (M.mem_fixedEndEdges edge).mp fixed
    have arity := hpath.nonemptyEndArity edge .fixed form
    obtain ⟨port, member⟩ := Finset.card_pos.mp
      (by omega : 0 < (M.portsOfEdge edge).card)
    have edgeRead := (M.mem_portsOfEdge edge port).mp member
    have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom :=
      (whole port).mpr ⟨onlyAtom _, by rw [edgeRead]; exact form⟩
    exact (M.isEndOnSide_iff side edge).mpr
      ⟨(M.mem_endEdges edge).mpr (Or.inr (Or.inl form)),
        Or.inr ⟨port, member, sameSide port portFixed⟩⟩
  · intro onSide
    rcases (M.isEndOnSide_iff side edge).mp onSide with
      ⟨_, empty | ⟨port, member, portSide⟩⟩
    · exact False.elim (noEmpty edge empty)
    · have portFixed : port ∈ M.fixedPiecePortsAt Finset.univ Finset.univ atom := by
        rw [exactPorts]
        exact (M.mem_portsAtAtomOnSide atom side port).mpr ⟨onlyAtom _, portSide⟩
      have form := ((whole port).mp portFixed).2
      have edgeRead := (M.mem_portsOfEdge edge port).mp member
      rw [edgeRead] at form
      exact (M.mem_fixedEndEdges edge).mpr form

/-- The actual whole elementary singleton component is intrinsically
all-top-fixed, all-bottom-fixed, or has genuine mixed fixed ports and is O.
No selected fixed ports or carrier classification are premises. -/
theorem canonical_singleton_fixed_sides_exhaustive
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData source wellFormed {component}).incidence.Definition73AtomLinearization)
    (one : (componentRestrictionData source wellFormed {component}).incidence.atomCount = 1)
    (shape : (componentRestrictionData source wellFormed {component}).incidence.PieceIsTwoAt
      Finset.univ Finset.univ (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) :
    let target := componentRestrictionData source wellFormed {component}
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    (∀ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsTopEnd edge) ∨
    (∀ edge : target.incidence.Edge,
      edge ∈ target.incidence.fixedEndEdges ↔ target.incidence.IsBottomEnd edge) ∨
    ∃ upper lower : target.incidence.Port,
      target.incidence.atomKind atom = .O ∧
        target.incidence.portAtom upper = atom ∧
        target.incidence.portAtom lower = atom ∧
        target.incidence.portSide upper = .top ∧
        target.incidence.portSide lower = .bottom ∧
        target.incidence.edgeForm (target.incidence.portEdge upper) = .nonemptyEnd .fixed ∧
        target.incidence.edgeForm (target.incidence.portEdge lower) = .nonemptyEnd .fixed := by
  classical
  let target := componentRestrictionData source wellFormed {component}
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have hasAtom : (source.incidence.moleculeComponentAtoms component).Nonempty := by
    let realization :=
      ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
        wellFormed {component}
    let retained := realization.atomEquiv.symm atom
    obtain ⟨anchor, side, selected, incidence⟩ :=
      (source.mem_atomsInMoleculeComponents_iff {component} retained.1).mp retained.2
    refine ⟨retained.1, (source.incidence.mem_moleculeComponentAtoms component retained.1).mpr
      ⟨anchor, side, ?_, incidence⟩⟩
    change source.incidence.moleculeComponentOfEdge anchor ∈ {component} at selected
    exact Finset.mem_singleton.mp selected
  have noEmpty := AtomBearingComponentNoEmpty.canonical_singleton_has_no_empty_edge
    source wellFormed component hasAtom
  have cardinal : Fintype.card target.incidence.Atom = 1 := by
    simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have onlyAtom (other : target.incidence.Atom) : other = atom :=
    (unique other).trans (unique atom).symm
  by_cases allTop : ∀ port ∈ target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom,
      target.incidence.portSide port = .top
  · exact Or.inl fun edge => fixed_iff_endOnSide_of_fixed_ports target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
      targetWellFormed.atomsHaveTwoBottomPorts atom onlyAtom noEmpty shape.1 .top allTop edge
  by_cases allBottom : ∀ port ∈ target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom,
      target.incidence.portSide port = .bottom
  · exact Or.inr (Or.inl fun edge => fixed_iff_endOnSide_of_fixed_ports target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
      targetWellFormed.atomsHaveTwoBottomPorts atom onlyAtom noEmpty shape.1 .bottom allBottom edge)
  push Not at allTop allBottom
  obtain ⟨lower, lowerMem, lowerNotTop⟩ := allTop
  obtain ⟨upper, upperMem, upperNotBottom⟩ := allBottom
  have lowerSide : target.incidence.portSide lower = .bottom := by
    cases side : target.incidence.portSide lower with
    | bottom => rfl
    | top => exact False.elim (lowerNotTop side)
  have upperSide : target.incidence.portSide upper = .top := by
    cases side : target.incidence.portSide upper with
    | top => rfl
    | bottom => exact False.elim (upperNotBottom side)
  have hO : target.incidence.atomKind atom = .O := by
    cases kind : target.incidence.atomKind atom with
    | O => rfl
    | C =>
      rcases shape.2.1 kind with sameTop | sameBottom
      · have impossible := lowerSide.symm.trans (sameTop lower lowerMem)
        cases impossible
      · have impossible := upperSide.symm.trans (sameBottom upper upperMem)
        cases impossible
  have whole (port : target.incidence.Port) :
      port ∈ target.incidence.fixedPiecePortsAt Finset.univ Finset.univ atom ↔
        target.incidence.portAtom port = atom ∧
          target.incidence.edgeForm (target.incidence.portEdge port) = .nonemptyEnd .fixed := by
    rw [target.incidence.mem_fixedPiecePortsAt,
      target.incidence.piecePortForm_of_inside (target.incidence.segmentIntact_univ _)
        (target.incidence.segmentIntact_univ _)]
  exact Or.inr (Or.inr ⟨upper, lower, hO, ((whole upper).mp upperMem).1,
    ((whole lower).mp lowerMem).1, upperSide, lowerSide,
    ((whole upper).mp upperMem).2, ((whole lower).mp lowerMem).2⟩)

end

end Boltzmann.Molecule.ActualElementaryFixedSideExhaustion
