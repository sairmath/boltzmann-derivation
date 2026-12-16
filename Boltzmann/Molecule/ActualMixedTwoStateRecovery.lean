module

public import Boltzmann.Molecule.ActualMixedTwoNativeInsertion

/-!
The genuine one-atom mixed kernel restores the same complete local state
from its actual fixed restriction and serial phases, changing only its
signed clock. This coordinate lemma is consumed by the actual cut-reader
proof; it is not a supplied source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoStateRecovery

open Classical MeasureTheory
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors

noncomputable section

/-- The mixed kernel's actual seed and output reconstruct every local edge
and clock. The two fixed labels are TOP0 and BOTTOM1; their serial partners
come from the same state. There are no discarded empty coordinates. -/
theorem single_atom_mixed_update_eq
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (hpath : M.LinePathWellFormed)
    (onlyAtom : ∀ other : M.Atom, other = atom)
    (noEmpty : ∀ edge : M.Edge, M.edgeForm edge ≠ .emptyEnd)
    (p : M.Definition73AtomBranchPresentation atom)
    (bottomShape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = p.topEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (fixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (fixedRead : definition73RestrictFixedPhase d M state.1 = fixed)
    (serial : p.outgoingPhasePair state.1 = p.incomingPhasePair state.1)
    (time : ℝ) :
    let pair := fixedPairChart d hpath p fixedShape fixed
    let seed := definition73BottomSeed
      ((bottomPairChart d hpath p bottomShape).symm pair)
    p.updateAllEdgePhaseTimeState seed (pair, time) =
      (state.1, Function.update state.2 atom time) := by
  intro pair seed
  have pairRead : pair = p.incomingPhasePair state.1 := by
    change fixedPairChart d hpath p fixedShape fixed = _
    rw [← fixedRead, fixedPairChart_restrict]
    apply Prod.ext
    · change state.1 (p.topEdgeAtSlot 0) = state.1 (p.bottomEdgeAtSlot 0)
      exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) serial
    · rfl
  have seedRead : p.incomingPhasePair seed.1 = p.incomingPhasePair state.1 :=
    (bottomPairChart_symm_incoming d hpath p bottomShape pair).trans pairRead
  have bottomRead (slot : Fin 2) :
      (p.updateAllEdgePhaseTimeState seed (pair, time)).1
        (p.bottomEdgeAtSlot slot) = state.1 (p.bottomEdgeAtSlot slot) := by
    have bottom : M.IsBottomEnd (p.bottomEdgeAtSlot slot) := by
      apply (bottomShape _).mpr
      fin_cases slot
      · exact Or.inl rfl
      · exact Or.inr rfl
    have notTop : p.bottomEdgeAtSlot slot ∉ p.outgoingEdgeSupport := by
      intro member
      exact hpath.not_edgeAtAtomOnSide_top_of_bottomEnd bottom (noEmpty _) atom
        ((p.mem_outgoingEdgeSupport_iff _).mp member)
    rw [p.updateAllEdgePhaseTimeState_phase_apply_of_not_mem seed (pair, time)
      (p.bottomEdgeAtSlot slot) notTop]
    fin_cases slot
    · exact congrArg Prod.fst seedRead
    · exact congrArg Prod.snd seedRead
  have topRead (slot : Fin 2) :
      (p.updateAllEdgePhaseTimeState seed (pair, time)).1
        (p.topEdgeAtSlot slot) = state.1 (p.topEdgeAtSlot slot) := by
    rw [p.updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot hpath]
    have same := serial.trans pairRead.symm
    fin_cases slot
    · exact (congrArg Prod.fst same).symm
    · exact (congrArg Prod.snd same).symm
  apply Prod.ext
  · funext edge
    obtain ⟨port, rfl⟩ := (M.edge_ne_emptyEnd_iff_exists_port hpath edge).mp (noEmpty edge)
    cases side : M.portSide port with
    | bottom =>
      have member : port ∈ M.bottomPortsAt atom :=
        (M.mem_bottomPortsAt atom port).mpr ⟨onlyAtom _, side⟩
      rcases p.bottom_exhaustive port member with same | same
      · rw [same]
        exact bottomRead 0
      · rw [same]
        exact bottomRead 1
    | top =>
      have member : port ∈ M.topPortsAt atom :=
        (M.mem_topPortsAt atom port).mpr ⟨onlyAtom _, side⟩
      rcases p.top_exhaustive port member with same | same
      · rw [same]
        exact topRead 0
      · rw [same]
        exact topRead 1
  · funext other
    rw [onlyAtom other, p.updateAllEdgePhaseTimeState_time_self]
    exact (Function.update_self atom time state.2).symm

/-- Updating the actual fixed output clock changes exactly its original
clock under full recovery. All phases and every free clock remain literal. -/
theorem recoverOriginalCutPair_update_fixed_clock
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence)
    (fixedState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence)
    (atom : (generalCutOutputData data wf selection false).incidence.Atom)
    (time : ℝ) :
    recoverOriginalCutPair data wf selection d
      (freeState, (fixedState.1, Function.update fixedState.2 atom time)) =
      ((recoverOriginalCutPair data wf selection d (freeState, fixedState)).1,
        Function.update
          (recoverOriginalCutPair data wf selection d (freeState, fixedState)).2
          (generalCutOutputAtomEquiv data wf selection false atom).val time) := by
  apply Prod.ext
  · rfl
  · funext original
    obtain ⟨output, rfl⟩ := (generalCutOutputAtomSumEquiv data wf selection).surjective original
    cases output with
    | inl free =>
      have distinct :
          (generalCutOutputAtomEquiv data wf selection true free).val ≠
            (generalCutOutputAtomEquiv data wf selection false atom).val := by
        intro same
        have bad := (generalCutOutputAtomSumEquiv data wf selection).injective
          ((generalCutOutputAtomSumEquiv_inl data wf selection free).trans
            (same.trans (generalCutOutputAtomSumEquiv_inr data wf selection atom).symm))
        cases bad
      rw [generalCutOutputAtomSumEquiv_inl, recoverOriginalCutPair_free_time]
      change freeState.2 free = Function.update
        (recoverOriginalCutPair data wf selection d (freeState, fixedState)).2
        (generalCutOutputAtomEquiv data wf selection false atom).val time
        (generalCutOutputAtomEquiv data wf selection true free).val
      rw [Function.update_of_ne distinct,
        recoverOriginalCutPair_free_time]
    | inr fixed =>
      rw [generalCutOutputAtomSumEquiv_inr, recoverOriginalCutPair_fixed_time]
      change Function.update fixedState.2 atom time fixed = Function.update
        (recoverOriginalCutPair data wf selection d (freeState, fixedState)).2
        (generalCutOutputAtomEquiv data wf selection false atom).val time
        (generalCutOutputAtomEquiv data wf selection false fixed).val
      by_cases same : fixed = atom
      · subst fixed
        simp only [Function.update_self]
      · have distinct :
            (generalCutOutputAtomEquiv data wf selection false fixed).val ≠
              (generalCutOutputAtomEquiv data wf selection false atom).val := by
          intro equality
          exact same ((generalCutOutputAtomEquiv data wf selection false).injective
            (Subtype.ext equality))
        rw [Function.update_of_ne same, Function.update_of_ne distinct,
          recoverOriginalCutPair_fixed_time]

/-- For the two actual cut readers of the same original state, the mixed
fixed update followed by the existing complete recovery changes only the
clock of its literal original atom. The fixed-coordinate and serial facts
are local coordinate conditions, supplied by the actual-reader lemmas. -/
theorem recover_original_mixed_update
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : (generalCutOutputData data wf selection false).incidence.Atom)
    (onlyAtom : ∀ other : (generalCutOutputData data wf selection false).incidence.Atom,
      other = atom)
    (p : (generalCutOutputData data wf selection false).incidence.Definition73AtomBranchPresentation atom)
    (bottomShape : ∀ edge : (generalCutOutputData data wf selection false).incidence.Edge,
      (generalCutOutputData data wf selection false).incidence.IsBottomEnd edge ↔
        edge = p.bottomEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (fixedShape : ∀ edge : (generalCutOutputData data wf selection false).incidence.Edge,
      edge ∈ (generalCutOutputData data wf selection false).incidence.fixedEndEdges ↔
        edge = p.topEdgeAtSlot 0 ∨ edge = p.bottomEdgeAtSlot 1)
    (fixed : Definition73FixedPhaseConfiguration d
      (generalCutOutputData data wf selection false).incidence)
    (time : ℝ) :
    let whole := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state
    let left := generalCutOutputState data wf selection true whole
    let right := generalCutOutputState data wf selection false whole
    let pair := fixedPairChart d
      (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
      p fixedShape fixed
    let seed := definition73BottomSeed
      ((bottomPairChart d
        (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
        p bottomShape).symm pair)
    definition73RestrictFixedPhase d
      (generalCutOutputData data wf selection false).incidence right.1 = fixed →
    p.outgoingPhasePair right.1 = p.incomingPhasePair right.1 →
    recoverOriginalCutPair data wf selection d
      (left, p.updateAllEdgePhaseTimeState seed (pair, time)) =
        (state.1, Function.update state.2
          (generalCutOutputAtomEquiv data wf selection false atom).val time) := by
  intro whole left right pair seed fixedRead serial
  have update := single_atom_mixed_update_eq
    (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed
    onlyAtom (ReviewerP814MixedTwoNativeInsertion.fixed_output_no_empty data wf selection)
    p bottomShape fixedShape fixed right fixedRead serial time
  change p.updateAllEdgePhaseTimeState seed (pair, time) =
    (right.1, Function.update right.2 atom time) at update
  rw [update, recoverOriginalCutPair_update_fixed_clock]
  have recovered : recoverOriginalCutPair data wf selection d (left, right) = state :=
    recoverOriginalCutPair_read data wf selection d state
  rw [recovered]

end
end Boltzmann.Molecule.ReviewerP814MixedTwoStateRecovery
