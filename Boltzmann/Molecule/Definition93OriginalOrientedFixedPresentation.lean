module

public import Boltzmann.Molecule.Definition93OriginalThirtyThreeAUniqueBond
public import Boltzmann.Molecule.Definition93OriginalFixedPortPresentation

/-!
# Original {33A} fixed coordinates in actual parent/child order



Locked arXiv:2408.07818v3, Definition8.11(4), printed71, and
Proposition9.3(1), complete printed78--79. The unique original bond orders
the two actual atoms: it is bottom at F and top at G. The genuine fixed-port
presentations are anchored in this order, with the fixed port at F in slot0
and the fixed port at G in slot1, each on its unchanged original side.

If the fixed-boundary theorem chose the opposite atom order, both serial
branches of its genuine presentations are swapped together. Original ports,
edge labels, sides, kinds and fixed flags remain unchanged. The complete
original fixed carrier and literal bottom/top bond slots are derived.

No no-empty or seven-edge hypothesis, prescribed fixed shape, new source
identity, reversal, contact or analytic premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalOrientedFixedPresentation

open Classical
open RawIncidence.Definition73AtomBranchPresentation

noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomSecond
  bottomSecond := presentation.bottomFirst
  topFirst := presentation.topSecond
  topSecond := presentation.topFirst
  bottomFirst_mem := presentation.bottomSecond_mem
  bottomSecond_mem := presentation.bottomFirst_mem
  topFirst_mem := presentation.topSecond_mem
  topSecond_mem := presentation.topFirst_mem
  bottomFirst_ne_second := Ne.symm presentation.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm presentation.topFirst_ne_second
  first_serial := presentation.second_serial
  second_serial := presentation.first_serial
  bottom_exhaustive port member := (presentation.bottom_exhaustive port member).symm
  top_exhaustive port member := (presentation.top_exhaustive port member).symm

private theorem swapped_zero {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (side : Side) :
    (if side = .bottom then (swapPresentation presentation).bottomPortAtSlot 0
      else (swapPresentation presentation).topPortAtSlot 0) =
    (if side = .bottom then presentation.bottomPortAtSlot 1
      else presentation.topPortAtSlot 1) := by
  cases side <;> rfl

private theorem swapped_one {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (side : Side) :
    (if side = .bottom then (swapPresentation presentation).bottomPortAtSlot 1
      else (swapPresentation presentation).topPortAtSlot 1) =
    (if side = .bottom then presentation.bottomPortAtSlot 0
      else presentation.topPortAtSlot 0) := by
  cases side <;> rfl

private theorem edge_anchor {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (slot : Fin 2) (port : M.Port)
    (anchor : (if side = .bottom then presentation.bottomPortAtSlot slot
      else presentation.topPortAtSlot slot) = port) :
    (if side = .bottom then presentation.bottomEdgeAtSlot slot
      else presentation.topEdgeAtSlot slot) = M.portEdge port := by
  cases side <;> exact congrArg M.portEdge anchor

/-- The actual parent/child order, literal fixed-port anchoring, complete
original fixed carrier and both original bond slots are obtained together
from whole {33A}, with no supplied orientation or fixed-shape premise. -/
theorem exists_oriented_anchored_original_fixed_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (regular : M.IsRegular)
    (shape : M.PieceIsThirtyThreeA Finset.univ Finset.univ) :
    ∃ F G : M.Atom, F ≠ G ∧ (∀ atom : M.Atom, atom = F ∨ atom = G) ∧
      ∃ (bond : M.Edge) (firstSide secondSide : Side) (firstPort secondPort : M.Port)
        (presentations : M.Definition73AtomBranchPresentationFamily)
        (firstBondSlot secondBondSlot : Fin 2),
        M.ParentVia bond F G ∧
        (∀ edge : M.Edge, M.edgeForm edge = .bond ↔ edge = bond) ∧
        M.portAtom firstPort = F ∧ M.portAtom secondPort = G ∧
        M.portSide firstPort = firstSide ∧ M.portSide secondPort = secondSide ∧
        M.edgeForm (M.portEdge firstPort) = .nonemptyEnd .fixed ∧
        M.edgeForm (M.portEdge secondPort) = .nonemptyEnd .fixed ∧
        (if firstSide = .bottom then (presentations F).bottomPortAtSlot 0
          else (presentations F).topPortAtSlot 0) = firstPort ∧
        (if secondSide = .bottom then (presentations G).bottomPortAtSlot 1
          else (presentations G).topPortAtSlot 1) = secondPort ∧
        M.portEdge firstPort ≠ M.portEdge secondPort ∧
        (∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
          edge = (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
            else (presentations F).topEdgeAtSlot 0) ∨
          edge = (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
            else (presentations G).topEdgeAtSlot 1)) ∧
        (presentations F).bottomEdgeAtSlot firstBondSlot = bond ∧
        (presentations G).topEdgeAtSlot secondBondSlot = bond := by
  obtain ⟨first, second, different, exhaustive, firstSide, secondSide,
      firstPort, secondPort, presentations, firstAtom, secondAtom, firstOriginalSide,
      secondOriginalSide, firstFixed, secondFixed, firstRead, secondRead,
      edgeDifferent, fixedShape⟩ :=
    OriginalFixedPortPresentation.exists_anchored_original_fixed_ports
      M hpath top bottom shape.1
  obtain ⟨bond, bondForm, uniqueBond⟩ :=
    OriginalThirtyThreeAUniqueBond.existsUnique_original_bond M hpath hacyclic regular shape
  have bondShape : ∀ edge : M.Edge, M.edgeForm edge = .bond ↔ edge = bond := by
    intro edge
    constructor
    · exact uniqueBond edge
    · intro equal
      rw [equal]
      exact bondForm
  have orientation : M.ParentVia bond first second ∨ M.ParentVia bond second first := by
    let certified : M.BondEdge := ⟨bond, bondForm⟩
    have endpoints := hpath.bondOrientation.parentVia_endpoints certified
    have endpointDifferent := hacyclic.parent_ne ⟨bond, endpoints⟩
    rcases exhaustive (hpath.bondOrientation.parentAtom certified) with parent | parent
    · rcases exhaustive (hpath.bondOrientation.childAtom certified) with child | child
      · exact False.elim (endpointDifferent (parent.trans child.symm))
      · exact Or.inl (by simpa only [parent, child] using endpoints)
    · rcases exhaustive (hpath.bondOrientation.childAtom certified) with child | child
      · exact Or.inr (by simpa only [parent, child] using endpoints)
      · exact False.elim (endpointDifferent (parent.trans child.symm))
  rcases orientation with forward | backward
  · obtain ⟨firstSlot, firstSlotRead, _⟩ :=
      M.existsUnique_definition73ParentBottomSlot_of_parentVia hpath presentations forward
    obtain ⟨secondSlot, secondSlotRead, _⟩ :=
      M.existsUnique_definition73ChildTopSlot_of_parentVia hpath presentations forward
    exact ⟨first, second, different, exhaustive, bond, firstSide, secondSide,
      firstPort, secondPort, presentations, firstSlot, secondSlot, forward, bondShape,
      firstAtom, secondAtom, firstOriginalSide, secondOriginalSide, firstFixed, secondFixed,
      firstRead, secondRead, edgeDifferent, fixedShape, firstSlotRead, secondSlotRead⟩
  · let swapped : M.Definition73AtomBranchPresentationFamily := fun atom =>
      swapPresentation (presentations atom)
    have newFirstRead :
        (if secondSide = .bottom then (swapped second).bottomPortAtSlot 0
          else (swapped second).topPortAtSlot 0) = secondPort :=
      (swapped_zero (presentations second) secondSide).trans secondRead
    have newSecondRead :
        (if firstSide = .bottom then (swapped first).bottomPortAtSlot 1
          else (swapped first).topPortAtSlot 1) = firstPort :=
      (swapped_one (presentations first) firstSide).trans firstRead
    have oldFirstEdge := edge_anchor (presentations first) firstSide 0 firstPort firstRead
    have oldSecondEdge := edge_anchor (presentations second) secondSide 1 secondPort secondRead
    have newFirstEdge := edge_anchor (swapped second) secondSide 0 secondPort newFirstRead
    have newSecondEdge := edge_anchor (swapped first) firstSide 1 firstPort newSecondRead
    have newFixedShape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
        edge = (if secondSide = .bottom then (swapped second).bottomEdgeAtSlot 0
          else (swapped second).topEdgeAtSlot 0) ∨
        edge = (if firstSide = .bottom then (swapped first).bottomEdgeAtSlot 1
          else (swapped first).topEdgeAtSlot 1) := by
      intro edge
      rw [newFirstEdge, newSecondEdge]
      have original := fixedShape edge
      rw [oldFirstEdge, oldSecondEdge] at original
      exact original.trans or_comm
    obtain ⟨firstSlot, firstSlotRead, _⟩ :=
      M.existsUnique_definition73ParentBottomSlot_of_parentVia hpath swapped backward
    obtain ⟨secondSlot, secondSlotRead, _⟩ :=
      M.existsUnique_definition73ChildTopSlot_of_parentVia hpath swapped backward
    exact ⟨second, first, different.symm, (fun atom => (exhaustive atom).symm),
      bond, secondSide, firstSide, secondPort, firstPort, swapped, firstSlot, secondSlot,
      backward, bondShape, secondAtom, firstAtom, secondOriginalSide, firstOriginalSide,
      secondFixed, firstFixed, newFirstRead, newSecondRead, edgeDifferent.symm,
      newFixedShape, firstSlotRead, secondSlotRead⟩

end

end Boltzmann.Molecule.OriginalOrientedFixedPresentation
