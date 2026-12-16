module

public import Boltzmann.Molecule.Definition93OutgoingOMixedBottomChart
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Original two-update readers without an all-bottom fixed-end assumption

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The actual outgoing bond F.top(slot)=G.bottom0 has three original bottom
ends regardless of which other ends are fixed. Their exact classification
gives all phase and signed-clock readbacks after the SAME F-then-G update.
No fixed-end shape is assumed and no top-fixed edge is retagged or declared
unchanged under arbitrary outputs. Only actual bottom phases are unchanged.

The first incoming pair, both literal output/time pairs, and G's selected
F-output/inherited-bottom input are retained in one state. This supports
original-test support transport in the new mixed-fixed O orientation.
These algebraic readers require neither contact equations nor a measure,
O-serial equality, positive radius or integrability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingUnfixedDoubleUpdateReadback

open Classical OutgoingOMixedBottomChart

noncomputable section

/-- Literal two-update phase and real-clock readers, retaining all original
bottom labels and making no assertion that arbitrary top-fixed phases stay
unchanged. No all-bottom fixed-end hypothesis is required. -/
theorem double_update_readbacks_without_fixed_shape
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (outputF outputG : Definition73LocalPhaseTimeOutput d) :
    let seed := definition73BottomSeed bottom
    let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
    let finalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
    (presentations F).incomingPhasePair finalState.1 =
        (seed.1 ((presentations F).bottomEdgeAtSlot 0),
          seed.1 ((presentations F).bottomEdgeAtSlot 1)) ∧
      (presentations F).kernelOutputCoordinates finalState = outputF ∧
      (presentations G).incomingPhasePair middle.1 =
        (definition73PhasePairAtSlot outputF.1 slot,
          seed.1 ((presentations G).bottomEdgeAtSlot 1)) ∧
      (presentations G).incomingPhasePair finalState.1 =
        (definition73PhasePairAtSlot outputF.1 slot,
          seed.1 ((presentations G).bottomEdgeAtSlot 1)) ∧
      (presentations G).kernelOutputCoordinates finalState = outputG ∧
      (∀ edge : data.incidence.BottomEnd, finalState.1 edge.1 = bottom edge) := by
  let hp := wellFormed.linePathWellFormed
  let seed := definition73BottomSeed bottom
  let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
  let finalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
  have bottomF0 : data.incidence.IsBottomEnd ((presentations F).bottomEdgeAtSlot 0) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)
  have bottomF1 : data.incidence.IsBottomEnd ((presentations F).bottomEdgeAtSlot 1) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))
  have bottomG1 : data.incidence.IsBottomEnd ((presentations G).bottomEdgeAtSlot 1) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))
  have bottomRead (edge : data.incidence.BottomEnd) :
      finalState.1 edge.1 = bottom edge := by
    calc
      _ = middle.1 edge.1 :=
        (presentations G).updateOutgoingAllEdgePhase_apply_bottomEnd
          hp middle.1 outputG.1 edge.1 edge.2
      _ = seed.1 edge.1 :=
        (presentations F).updateOutgoingAllEdgePhase_apply_bottomEnd
          hp seed.1 outputF.1 edge.1 edge.2
      _ = _ := definition73BottomSeed_bottom bottom edge
  have bottomPreserved (edge : data.incidence.BottomEnd) :
      finalState.1 edge.1 = seed.1 edge.1 :=
    (bottomRead edge).trans (definition73BottomSeed_bottom bottom edge).symm
  have firstOutput : (presentations F).kernelOutputCoordinates finalState = outputF := by
    calc
      _ = (presentations F).kernelOutputCoordinates middle :=
        RawIncidence.definition73KernelOutputCoordinates_updateState_of_ne
          hp presentations different.symm middle outputG
      _ = _ := Prod.ext
        ((presentations F).updateAllEdgePhaseTimeState_outgoingPhasePair hp seed outputF)
        ((presentations F).updateAllEdgePhaseTimeState_time_self seed outputF)
  have secondOutput : (presentations G).kernelOutputCoordinates finalState = outputG :=
    Prod.ext
      ((presentations G).updateAllEdgePhaseTimeState_outgoingPhasePair hp middle outputG)
      ((presentations G).updateAllEdgePhaseTimeState_time_self middle outputG)
  have selectedRead (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      definition73PhasePairAtSlot ((presentations F).outgoingPhasePair state.1) slot =
        state.1 ((presentations F).topEdgeAtSlot slot) := by
    fin_cases slot <;> rfl
  have middleInput : (presentations G).incomingPhasePair middle.1 =
      (definition73PhasePairAtSlot outputF.1 slot,
        seed.1 ((presentations G).bottomEdgeAtSlot 1)) := by
    apply Prod.ext
    · change middle.1 ((presentations G).bottomEdgeAtSlot 0) = _
      rw [secondBond, ← firstBond]
      exact (presentations F).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
        hp seed outputF slot
    · exact (presentations F).updateOutgoingAllEdgePhase_apply_bottomEnd
        hp seed.1 outputF.1 ((presentations G).bottomEdgeAtSlot 1) bottomG1
  have finalInput : (presentations G).incomingPhasePair finalState.1 =
      (definition73PhasePairAtSlot outputF.1 slot,
        seed.1 ((presentations G).bottomEdgeAtSlot 1)) := by
    apply Prod.ext
    · change finalState.1 ((presentations G).bottomEdgeAtSlot 0) = _
      rw [secondBond, ← firstBond]
      exact (selectedRead finalState).symm.trans
        (congrArg (fun phases => definition73PhasePairAtSlot phases slot)
          (congrArg Prod.fst firstOutput))
    · exact bottomPreserved ⟨(presentations G).bottomEdgeAtSlot 1, bottomG1⟩
  refine ⟨?_, firstOutput, middleInput, finalInput, secondOutput, bottomRead⟩
  · apply Prod.ext
    · exact bottomPreserved ⟨(presentations F).bottomEdgeAtSlot 0, bottomF0⟩
    · exact bottomPreserved ⟨(presentations F).bottomEdgeAtSlot 1, bottomF1⟩

end

end Boltzmann.Molecule.OutgoingUnfixedDoubleUpdateReadback
