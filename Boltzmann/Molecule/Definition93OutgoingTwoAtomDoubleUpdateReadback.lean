module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomBottomCarriers
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Exact original readers after the outgoing two-atom double update

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the original-coordinate prerequisite for the outgoing
j=3/j=4 source and its SAME-Q support witness.

The original bottom seed is updated at F and then G. Both incoming F
coordinates remain the original seed coordinates; F's ordered output and
signed clock survive G's update. G reads the selected literal F output
and the inherited G.bottom1 phase, both before and after its own update.
G's output and signed clock are read back exactly. Every original bottom
phase, hence every original fixed phase in this geometry, is unchanged.

These identities hold for arbitrary supplied local phase-time outputs.
No C/O collision equation, O input-output equality, contact, time-domain,
source law, atom schedule or integrability premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingTwoAtomDoubleUpdateReadback

open Classical OutgoingTwoAtomBottomCarriers

noncomputable section

/-- All original incoming, outgoing, fixed-boundary and real-clock readers
of the literal F-then-G raw update. The arbitrary local outputs are not
assumed to satisfy a collision law. -/
theorem double_update_readbacks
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
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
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
      (∀ edge : data.incidence.BottomEnd, finalState.1 edge.1 = bottom edge) ∧
      (∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
        finalState.1 edge = seed.1 edge) := by
  let hp := wellFormed.linePathWellFormed
  let seed := definition73BottomSeed bottom
  let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
  let finalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
  have bottomF0 : data.incidence.IsBottomEnd ((presentations F).bottomEdgeAtSlot 0) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty _).mpr (Or.inl rfl)
  have bottomF1 : data.incidence.IsBottomEnd ((presentations F).bottomEdgeAtSlot 1) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty _).mpr (Or.inr (Or.inl rfl))
  have bottomG1 : data.incidence.IsBottomEnd ((presentations G).bottomEdgeAtSlot 1) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty _).mpr (Or.inr (Or.inr rfl))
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
  refine ⟨?_, firstOutput, middleInput, finalInput, secondOutput, bottomRead, ?_⟩
  · apply Prod.ext
    · exact bottomPreserved ⟨(presentations F).bottomEdgeAtSlot 0, bottomF0⟩
    · exact bottomPreserved ⟨(presentations F).bottomEdgeAtSlot 1, bottomF1⟩
  · intro edge fixed
    exact bottomPreserved ⟨edge,
      fixedEnd_isBottomEnd data F G presentations fixed_shape edge fixed⟩

end

end Boltzmann.Molecule.OutgoingTwoAtomDoubleUpdateReadback
