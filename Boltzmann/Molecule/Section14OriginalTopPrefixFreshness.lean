module

public import Boltzmann.Molecule.Section14OriginalTreeCoordinates
public import Boltzmann.Molecule.Definition73TerminalGrowingLiveTopPhase
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# Original free top coordinates survive every later scheduled update

The actual frontier reaches a nonempty original top port at its own atom
and cannot overwrite that endpoint. Consequently no later scheduled atom
uses its owner line. This is the original-coordinate invariant needed to
iterate the angular step without identifying an arbitrary intermediate
live configuration with the original full top tuple.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical BackwardPrefixSuccessor

noncomputable section

variable {M : RawIncidence}

private theorem frontier_topEnd_persists
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (line : M.Line)
    (nonempty : M.edgeForm (hpath.lineEnds.topEndOf line).1 ≠ .emptyEnd)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (reached : schedule.definition73ScheduledFrontierEdges hpath presentations
      count hcount line = (hpath.lineEnds.topEndOf line).1)
    (later : ℕ) (hle : count ≤ later) (hlater : later ≤ M.atomCount) :
    schedule.definition73ScheduledFrontierEdges hpath presentations later hlater line =
      (hpath.lineEnds.topEndOf line).1 := by
  revert hlater
  induction later, hle using Nat.le_induction with
  | base =>
      intro hlater
      exact reached
  | succ later hle ih =>
      intro hlater
      have previousBound : later ≤ M.atomCount :=
        Nat.le_trans (Nat.le_succ later) hlater
      have previous := ih previousBound
      let index : Fin M.atomCount := ⟨later, Nat.lt_of_succ_le hlater⟩
      let presentation := presentations (schedule.atomAt index)
      have absent (port : M.Port)
          (member : port ∈ M.bottomPortsAt (schedule.atomAt index)) :
          line ≠ M.lineOfEdge (M.portEdge port) := by
        intro same
        have actual := schedule.definition73ScheduledFrontierEdges_bottomPort
          hpath presentations index port member
        rw [← same] at actual
        have edgeEq : M.portEdge port = (hpath.lineEnds.topEndOf line).1 :=
          actual.symm.trans previous
        exact hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
          (hpath.lineEnds.topEndOf line).2 nonempty (schedule.atomAt index)
          (edgeEq ▸ M.edgeAtAtomOnBottom_portEdge member)
      rw [definition73ScheduledFrontierEdges_succ]
      change Function.update
        (Function.update
          (schedule.definition73ScheduledFrontierEdges hpath presentations later previousBound)
          (M.lineOfEdge (M.portEdge presentation.bottomFirst))
          (M.portEdge presentation.topFirst))
        (M.lineOfEdge (M.portEdge presentation.bottomSecond))
        (M.portEdge presentation.topSecond) line = _
      rw [Function.update_of_ne (absent _ presentation.bottomSecond_mem),
        Function.update_of_ne (absent _ presentation.bottomFirst_mem)]
      exact previous

/-- Once the actual schedule visits an original nonempty top port,
its owner-line frontier is that same literal top end at every later count. -/
theorem section14_frontier_at_original_top_port
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (port : M.Port) (member : port ∈ M.topPortsAt (schedule.atomAt index))
    (isTop : M.IsTopEnd (M.portEdge port))
    (count : ℕ) (after : index.val + 1 ≤ count) (bounded : count ≤ M.atomCount) :
    schedule.definition73ScheduledFrontierEdges path presentations count bounded
      (M.lineOfEdge (M.portEdge port)) = M.portEdge port := by
  let line := M.lineOfEdge (M.portEdge port)
  have endEq : (path.lineEnds.topEndOf line).1 = M.portEdge port :=
    congrArg Subtype.val (path.lineEnds.topEndOf_lineOfEdge ⟨M.portEdge port, isTop⟩)
  have nonempty : M.edgeForm (path.lineEnds.topEndOf line).1 ≠ .emptyEnd := by
    rw [endEq]
    exact M.portEdge_ne_emptyEnd path port
  let presentation := presentations (schedule.atomAt index)
  have distinct := actualBottomOwnerPair_distinct schedule path presentations index
  have reached : schedule.definition73ScheduledFrontierEdges path presentations
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) line = (path.lineEnds.topEndOf line).1 := by
    rw [definition73ScheduledFrontierEdges_succ]
    change Function.update
      (Function.update
        (schedule.definition73ScheduledFrontierEdges path presentations index.val (Nat.le_of_lt index.isLt))
        (M.lineOfEdge (M.portEdge presentation.bottomFirst)) (M.portEdge presentation.topFirst))
      (M.lineOfEdge (M.portEdge presentation.bottomSecond)) (M.portEdge presentation.topSecond) line = _
    rcases presentation.top_exhaustive port member with first | second
    · have edgeEq : M.portEdge presentation.topFirst = (path.lineEnds.topEndOf line).1 :=
        (congrArg M.portEdge first).symm.trans endEq.symm
      have owner : M.lineOfEdge (M.portEdge presentation.bottomFirst) = line :=
        presentation.first_serial.2.2.trans
          ((congrArg M.lineOfEdge edgeEq).trans (path.lineEnds.lineOfEdge_topEndOf line))
      have notSecond : line ≠ M.lineOfEdge (M.portEdge presentation.bottomSecond) :=
        fun same => distinct (owner.trans same)
      rw [Function.update_of_ne notSecond, owner, Function.update_self]
      exact edgeEq
    · have edgeEq : M.portEdge presentation.topSecond = (path.lineEnds.topEndOf line).1 :=
        (congrArg M.portEdge second).symm.trans endEq.symm
      have owner : M.lineOfEdge (M.portEdge presentation.bottomSecond) = line :=
        presentation.second_serial.2.2.trans
          ((congrArg M.lineOfEdge edgeEq).trans (path.lineEnds.lineOfEdge_topEndOf line))
      rw [owner, Function.update_self]
      exact edgeEq
  exact (frontier_topEnd_persists schedule path presentations line nonempty
    (index.val + 1) (Nat.succ_le_of_lt index.isLt) reached count after bounded).trans endEq

/-- Neither owner of a later scheduled atom is the original top-port
line. Hence both literal backward updates leave that free input untouched. -/
theorem section14_original_top_line_ne_later_owners
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index later : Fin M.atomCount)
    (before : index.val < later.val)
    (port : M.Port) (member : port ∈ M.topPortsAt (schedule.atomAt index))
    (isTop : M.IsTopEnd (M.portEdge port)) :
    M.lineOfEdge (M.portEdge port) ≠ (actualBottomOwnerPair schedule presentations later).1 ∧
    M.lineOfEdge (M.portEdge port) ≠ (actualBottomOwnerPair schedule presentations later).2 := by
  have frontier := schedule.section14_frontier_at_original_top_port path presentations index port member isTop
    later.val (Nat.succ_le_of_lt before) (Nat.le_of_lt later.isLt)
  have absent (bottom : M.Port) (atBottom : bottom ∈ M.bottomPortsAt (schedule.atomAt later)) :
      M.lineOfEdge (M.portEdge port) ≠ M.lineOfEdge (M.portEdge bottom) := by
    intro same
    have current := schedule.definition73ScheduledFrontierEdges_bottomPort path presentations later bottom atBottom
    rw [← same] at current
    have edgeEq := current.symm.trans frontier
    exact path.not_edgeAtAtomOnSide_bottom_of_topEnd isTop (M.portEdge_ne_emptyEnd path port)
      (schedule.atomAt later) (edgeEq ▸ M.edgeAtAtomOnBottom_portEdge atBottom)
  exact ⟨absent _ (presentations (schedule.atomAt later)).bottomFirst_mem,
    absent _ (presentations (schedule.atomAt later)).bottomSecond_mem⟩

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

namespace Boltzmann.Molecule.LabeledMolecule

open Classical BackwardPrefixSuccessor RetainedFixedTopDisintegration

noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

/-- The ACTUAL free top selected in (14.7) is absent from both owner lines
of every later scheduled atom, directly from original tree coordinates. -/
theorem section14OriginalTreeFreeTop_ne_later_owners
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (index later : Fin M.data.incidence.atomCount) (before : index.val < later.val) :
    let freeLine := (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)
      (schedule.atomAt index)
    freeLine.1 ≠ (actualBottomOwnerPair schedule presentations later).1 ∧
      freeLine.1 ≠ (actualBottomOwnerPair schedule presentations later).2 := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let freeLine := (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)
    (schedule.atomAt index)
  obtain ⟨port, member, attached⟩ := M.section14OriginalTreeFreeTopLineEquiv_top_at_atom
    uniqueRoot connected hasAtom allDescendants rhoZero (schedule.atomAt index)
  have isTop : B.data.incidence.IsTopEnd (B.data.incidence.portEdge port) :=
    attached.symm ▸ (B.wellFormed.lineEndWellFormed.topEndOf freeLine.1).2
  have owner : B.data.incidence.lineOfEdge (B.data.incidence.portEdge port) = freeLine.1 :=
    (congrArg B.data.incidence.lineOfEdge attached).trans
      (B.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf freeLine.1)
  have different := schedule.section14_original_top_line_ne_later_owners B.wellFormed.linePathWellFormed
    presentations index later before port member isTop
  exact ⟨fun same => different.1 (owner.trans same), fun same => different.2 (owner.trans same)⟩

/-- The two actual backward owner writes leave every earlier original
free-top input unchanged, for arbitrary phases and complete live tuples. -/
theorem section14OriginalTreeFreeTop_backward_update {d : ℕ}
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (index later : Fin M.data.incidence.atomCount) (before : index.val < later.val)
    (top : Definition73LinePhaseConfiguration d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)
    (first second : PhasePoint d) :
    let freeLine := (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)
      (schedule.atomAt index)
    let owners := actualBottomOwnerPair schedule presentations later
    Function.update (Function.update top owners.1 first) owners.2 second freeLine.1 = top freeLine.1 := by
  have different := M.section14OriginalTreeFreeTop_ne_later_owners uniqueRoot connected hasAtom
    allDescendants rhoZero schedule presentations index later before
  dsimp only
  rw [Function.update_of_ne different.2, Function.update_of_ne different.1]

end

end Boltzmann.Molecule.LabeledMolecule
