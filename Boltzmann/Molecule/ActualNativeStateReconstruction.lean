module

public import Boltzmann.Molecule.ActualNativeOContactFactor
public import Boltzmann.Molecule.ActualGroupedRootPrefix

/-!
# The actual restored whole source reads the SAME native contact state

The Section 9 retained-kernel continuation must refer to one original full
state, not separately aligned native data. On the actual O equations, the
proved local-root recovery restores its complete terminal restriction,
including the unique fixed edge and the literal original atom clock.
All other original clocks and all later copied dependencies are retained.
This is a pointwise geometric identity, not a new source-measure equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativeStateReconstruction

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalStarOrigin ActualTerminalAtomPartition ActualTerminalRootGrouping
open ActualTerminalStarBlocks ActualTerminalClassStarSource ActualTerminalNativeVectorLaw
open ActualTerminalNativeRootRecovery ActualTerminalNativeContinuationReadback
open ActualNonownerNativeCopyFactor ActualCutTreeRegularContact ActualGroupedRootPrefix
open ActualNativeOContactFactor

noncomputable section

/-- A whole-three terminal has one fixed end, independently of the chosen presentation. -/
theorem unique_fixed
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (first second : Definition73FixedEdge (terminalData tree terminal).incidence) :
    first = second := by
  let selected : Finset (TerminalComponent tree) := {terminal}
  have three : ∀ t ∈ selected,
      (terminalData tree t).incidence.PieceIsThree Finset.univ Finset.univ := by
    intro t member
    have same : t = terminal := Finset.mem_singleton.mp member
    subst t
    exact shape
  obtain ⟨_atom, _p, _side, _H, _F, _R, _one, fixedShape,
    _slots, _forms, _injectiveF, _injectiveR, _disjoint⟩ :=
    ActualSelectedSingletonSlots.exists_selected_singleton_slots tree selected three
  let here : ↥selected := ⟨terminal, Finset.mem_singleton_self terminal⟩
  apply Subtype.ext
  exact ((fixedShape here first.val).mp first.property).trans
    ((fixedShape here second.val).mp second.property).symm

/-- Rebuilding the complete original source from an actual native O output
preserves its full terminal phase/time state, not only its STAR coordinates.
The fixed side can be bottom or top, with the SAME supplied presentation. -/
theorem terminalState_recovered_O_output
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (atom : (terminalData tree terminal).incidence.Atom) (side : Side)
    (fixedSlot : (nativeFixed tree terminal copy).val =
      if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
        else (presentations atom).topEdgeAtSlot 0)
    (copySlot : (nativeStar tree terminal copy).val =
      if side = .bottom then (presentations atom).topEdgeAtSlot 0
        else (presentations atom).bottomEdgeAtSlot 0)
    (d : ℕ) (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (overlap : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1)
    (fixedValue : state.1 (nativeFixed tree terminal copy).val =
      earlierRoots tree terminal d grouped
        ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩) :
    let phases : Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence :=
      fun edge => state.1 edge.val
    let rebuilt := replaceGrouped tree terminal d grouped (rootRecover tree terminal d phases)
    terminalState tree d fixed
      (starReader tree d (groupedBlockReader tree d rebuilt),
        Function.update times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) (state.2 atom))
      terminal = state := by
  intro phases rebuilt
  have read := (native_reader_recovery_of_overlap tree terminal shape copy presentations atom
    side fixedSlot copySlot d (earlierRoots tree terminal d grouped) state overlap fixedValue).2
  have actualRead := terminalReader_replaceGrouped tree terminal d grouped
    (rootRecover tree terminal d phases)
  apply Prod.ext
  · funext edge
    by_cases star : edge ∈ (terminalData tree terminal).incidence.starEdges
    · let target : Definition73StarEdge (terminalData tree terminal).incidence := ⟨edge, star⟩
      change definition73GlueFixedPhase d (terminalData tree terminal).incidence _ _ target.val = _
      rw [definition73GlueFixedPhase_apply_star, terminalMeasurableEquiv_phase]
      exact (congrFun actualRead target).symm.trans (congrFun read target)
    · let target : Definition73FixedEdge (terminalData tree terminal).incidence :=
        ⟨edge, ((terminalData tree terminal).incidence.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
      have same := unique_fixed tree terminal shape target (nativeFixed tree terminal copy)
      change definition73GlueFixedPhase d (terminalData tree terminal).incidence _ _ target.val = _
      rw [definition73GlueFixedPhase_apply_fixed, same, nativeFixed_eq_classRoot]
      have kept := congrFun (earlierRoots_replaceGrouped tree terminal d grouped
        (rootRecover tree terminal d phases))
        ⟨copy.1.val, owner_before_of_nonowned_bond tree terminal copy.1 copy.2⟩
      exact kept.trans ((congrArg state.1 (congrArg Subtype.val same)).trans fixedValue).symm
  · funext other
    obtain ⟨sole, all, _degree⟩ := shape
    have only (a : (terminalData tree terminal).incidence.Atom) : a = sole :=
      Finset.mem_singleton.mp (all ▸ Finset.mem_univ a)
    have same : other = atom := (only other).trans (only atom).symm
    subst other
    change (terminalMeasurableEquiv tree d _ terminal).2 atom = state.2 atom
    rw [clock_readback]
    exact Function.update_self _ _ _

end

end Boltzmann.Molecule.ActualNativeStateReconstruction
