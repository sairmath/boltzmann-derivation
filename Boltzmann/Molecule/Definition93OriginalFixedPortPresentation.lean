module

public import Boltzmann.Molecule.Definition93OriginalThirtyThreeFixedBoundary
public import Boltzmann.Molecule.Definition73SharedBondStateUpdate
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Literal fixed-port anchoring for a whole {33} molecule



Locked arXiv:2408.07818v3, Definition 7.3 and Definition 8.11(4),
printed pages64--65/71, and Proposition9.3(1), printed78--79.

The actual whole {33} predicate supplies the two distinct atoms and their
unique original fixed ports. Choose genuine local branch presentations so
that the first fixed port occupies slot0 and the second fixed port slot1,
each on its ORIGINAL side. Only simultaneous swaps of the two serial
branches are used; neither bottom/top sides nor fixed flags are changed.
The complete original fixed-edge carrier is then the two displayed edges.

No unique-bond, no-empty, seven-edge, atom-kind, orientation, source-law,
measure or analytic premise is introduced. This is a concrete choice of
literal port coordinates, not a claim of source equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalFixedPortPresentation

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

theorem exists_presentation_at_port
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (port : M.Port) (side : Side)
    (atAtom : M.portAtom port = atom) (onSide : M.portSide port = side)
    (slot : Fin 2) :
    ∃ presentation : M.Definition73AtomBranchPresentation atom,
      (if side = .bottom then presentation.bottomPortAtSlot slot
        else presentation.topPortAtSlot slot) = port := by
  obtain ⟨presentation⟩ :=
    RawIncidence.Definition73AtomBranchPresentation.nonempty M hpath bottom atom
  cases side with
  | bottom =>
      have member : port ∈ M.bottomPortsAt atom :=
        (M.mem_bottomPortsAt atom port).mpr ⟨atAtom, onSide⟩
      rcases presentation.bottom_exhaustive port member with first | second
      · fin_cases slot
        · refine ⟨presentation, ?_⟩
          change presentation.bottomFirst = port
          exact first.symm
        · refine ⟨swapPresentation presentation, ?_⟩
          change presentation.bottomFirst = port
          exact first.symm
      · fin_cases slot
        · refine ⟨swapPresentation presentation, ?_⟩
          change presentation.bottomSecond = port
          exact second.symm
        · refine ⟨presentation, ?_⟩
          change presentation.bottomSecond = port
          exact second.symm
  | top =>
      have member : port ∈ M.topPortsAt atom :=
        (M.mem_topPortsAt atom port).mpr ⟨atAtom, onSide⟩
      rcases presentation.top_exhaustive port member with first | second
      · fin_cases slot
        · refine ⟨presentation, ?_⟩
          change presentation.topFirst = port
          exact first.symm
        · refine ⟨swapPresentation presentation, ?_⟩
          change presentation.topFirst = port
          exact first.symm
      · fin_cases slot
        · refine ⟨swapPresentation presentation, ?_⟩
          change presentation.topSecond = port
          exact second.symm
        · refine ⟨presentation, ?_⟩
          change presentation.topSecond = port
          exact second.symm

/-- The original fixed ports of a whole {33} molecule can be placed in
slots0/1 at its two atoms, preserving their actual sides, literal labels
and the exact full fixed-edge carrier. All presentations are genuine
serial-pair presentations of the unchanged original incidence. -/
theorem exists_anchored_original_fixed_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (shape : M.PieceIsThirtyThree Finset.univ Finset.univ) :
    ∃ first second : M.Atom, first ≠ second ∧
      (∀ atom : M.Atom, atom = first ∨ atom = second) ∧
      ∃ (firstSide secondSide : Side) (firstPort secondPort : M.Port)
        (presentations : M.Definition73AtomBranchPresentationFamily),
        M.portAtom firstPort = first ∧ M.portAtom secondPort = second ∧
        M.portSide firstPort = firstSide ∧ M.portSide secondPort = secondSide ∧
        M.edgeForm (M.portEdge firstPort) = .nonemptyEnd .fixed ∧
        M.edgeForm (M.portEdge secondPort) = .nonemptyEnd .fixed ∧
        (if firstSide = .bottom then (presentations first).bottomPortAtSlot 0
          else (presentations first).topPortAtSlot 0) = firstPort ∧
        (if secondSide = .bottom then (presentations second).bottomPortAtSlot 1
          else (presentations second).topPortAtSlot 1) = secondPort ∧
        M.portEdge firstPort ≠ M.portEdge secondPort ∧
        (∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
          edge = (if firstSide = .bottom then (presentations first).bottomEdgeAtSlot 0
            else (presentations first).topEdgeAtSlot 0) ∨
          edge = (if secondSide = .bottom then (presentations second).bottomEdgeAtSlot 1
            else (presentations second).topEdgeAtSlot 1)) := by
  obtain ⟨first, second, different, exhaustive, firstPort, secondPort,
      firstAtom, secondAtom, firstFixed, secondFixed, edgeDifferent, fixedShape⟩ :=
    OriginalThirtyThreeFixedBoundary.exists_original_fixed_pair_and_exact_carrier
      M hpath.nonemptyEndArity top bottom shape
  obtain ⟨firstPresentation, firstAnchor⟩ := exists_presentation_at_port M hpath bottom
    first firstPort (M.portSide firstPort) firstAtom rfl 0
  obtain ⟨secondPresentation, secondAnchor⟩ := exists_presentation_at_port M hpath bottom
    second secondPort (M.portSide secondPort) secondAtom rfl 1
  let base : M.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty M hpath bottom atom).some
  let presentations : M.Definition73AtomBranchPresentationFamily :=
    Function.update (Function.update base first firstPresentation) second secondPresentation
  have atFirst : presentations first = firstPresentation := by
    dsimp only [presentations]
    rw [Function.update_of_ne different, Function.update_self]
  have atSecond : presentations second = secondPresentation := by
    exact Function.update_self second secondPresentation
      (Function.update base first firstPresentation)
  have firstRead :
      (if M.portSide firstPort = .bottom then (presentations first).bottomPortAtSlot 0
        else (presentations first).topPortAtSlot 0) = firstPort := by
    rw [atFirst]
    exact firstAnchor
  have secondRead :
      (if M.portSide secondPort = .bottom then (presentations second).bottomPortAtSlot 1
        else (presentations second).topPortAtSlot 1) = secondPort := by
    rw [atSecond]
    exact secondAnchor
  have firstEdge :
      (if M.portSide firstPort = .bottom then (presentations first).bottomEdgeAtSlot 0
        else (presentations first).topEdgeAtSlot 0) = M.portEdge firstPort := by
    by_cases onBottom : M.portSide firstPort = .bottom
    · rw [ite_eq_left onBottom] at firstRead ⊢
      exact congrArg M.portEdge firstRead
    · rw [ite_eq_right onBottom] at firstRead ⊢
      exact congrArg M.portEdge firstRead
  have secondEdge :
      (if M.portSide secondPort = .bottom then (presentations second).bottomEdgeAtSlot 1
        else (presentations second).topEdgeAtSlot 1) = M.portEdge secondPort := by
    by_cases onBottom : M.portSide secondPort = .bottom
    · rw [ite_eq_left onBottom] at secondRead ⊢
      exact congrArg M.portEdge secondRead
    · rw [ite_eq_right onBottom] at secondRead ⊢
      exact congrArg M.portEdge secondRead
  refine ⟨first, second, different, exhaustive, M.portSide firstPort, M.portSide secondPort,
    firstPort, secondPort, presentations, firstAtom, secondAtom, rfl, rfl,
    firstFixed, secondFixed, firstRead, secondRead, edgeDifferent, ?_⟩
  intro edge
  rw [firstEdge, secondEdge]
  exact fixedShape edge

end

end Boltzmann.Molecule.OriginalFixedPortPresentation
