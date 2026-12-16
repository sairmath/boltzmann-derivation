module

public import Boltzmann.Molecule.Definition75SmallestAtomStateUpdateBridge
public import Boltzmann.Molecule.Definition75SmallestAtomPhaseBridge

/-!
# Proposition 7.5: retained updates preserve the removed head boundary

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5
proof part 3, printed pages 64--67, especially the fixed head time and two
outgoing phases in (7.14).

The retained original-source atom is different from the removed current
atom, so writing its time leaves the head time unchanged. The two source
head upper phases are the phases read at the target replacement bottom
ends. Every target atom writes only top edges, never bottom ends, including
empty ends. The exact outgoing-write commutation therefore shows that
retained original-source updates preserve both head upper phases as well.

These are pointwise coordinate invariances for either original C/O kind.
The deletion certificate is still relative to the retagged source. No
kernel mass, unit Dirac, Markov, chronological window, global associated
Delta, physical indicator or complete (7.13)--(7.16) conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

/-- A literal bottom-end phase is outside the outgoing write support of
every atom. Empty bottom ends are covered by the top-edge exclusion. -/
theorem updateOutgoingAllEdgePhase_apply_bottomEnd
    {d : ℕ} {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (phases : Definition73AllEdgePhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (edge : M.Edge) (hbottom : M.IsBottomEnd edge) :
    presentation.updateOutgoingAllEdgePhase phases outgoing edge = phases edge := by
  apply presentation.updateOutgoingAllEdgePhase_apply_of_not_mem phases outgoing edge
  intro hmem
  simp only [outgoingEdgeSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hfirst | hsecond
  · apply presentation.not_isBottomEnd_topEdgeAtSlot hpath 0
    rw [presentation.topEdgeAtSlot_zero]
    exact hfirst ▸ hbottom
  · apply presentation.not_isBottomEnd_topEdgeAtSlot hpath 1
    rw [presentation.topEdgeAtSlot_one]
    exact hsecond ▸ hbottom

end RawIncidence.Definition73AtomBranchPresentation

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- Updating a retained original atom leaves the removed atom's original
time untouched. Distinctness comes from the retained-atom carrier itself. -/
theorem pullback_updateAllEdgePhaseTimeState_currentAtom_time
    {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    ((input.pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState
      state localOutput).2 input.currentAtom = state.2 input.currentAtom :=
  (input.pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState_time_of_ne
    state localOutput (input.retainedAtomEquiv.symm atom).2.symm

/-- The first original head upper phase is read at a target bottom end,
which cannot be written by any retained atom's outgoing update. -/
theorem pullback_updateOutgoingAllEdgePhase_firstHeadUpper
    {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (outgoing : PhasePoint d × PhasePoint d)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
        phases outgoing input.firstUpperIntegrationEdge.1 =
      phases input.firstUpperIntegrationEdge.1 := by
  rw [input.firstUpperIntegrationEdge_val]
  calc
    _ = input.deletion.upperRepresentativePhaseTransport
        ((input.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
          phases outgoing) input.deletion.firstReplacement :=
      (input.deletion.upperRepresentativePhaseTransport_firstReplacement _).symm
    _ = presentation.updateOutgoingAllEdgePhase
        (input.deletion.upperRepresentativePhaseTransport phases) outgoing
          input.deletion.firstReplacement := by
      rw [input.upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
        phases outgoing presentation]
    _ = input.deletion.upperRepresentativePhaseTransport phases
        input.deletion.firstReplacement :=
      presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
        input.deletionTarget_wellFormed.linePathWellFormed
        (input.deletion.upperRepresentativePhaseTransport phases) outgoing
        input.deletion.firstReplacement
        input.toRetaggedSmallestOAtomRemovalInput.firstReplacement_isBottomEnd
    _ = phases input.deletion.site.first.upper :=
      input.deletion.upperRepresentativePhaseTransport_firstReplacement phases

/-- The second original head upper phase is preserved for the same exact
target-bottom-end reason, including an empty replacement end. -/
theorem pullback_updateOutgoingAllEdgePhase_secondHeadUpper
    {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence)
    (outgoing : PhasePoint d × PhasePoint d)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    (input.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
        phases outgoing input.secondUpperIntegrationEdge.1 =
      phases input.secondUpperIntegrationEdge.1 := by
  rw [input.secondUpperIntegrationEdge_val]
  calc
    _ = input.deletion.upperRepresentativePhaseTransport
        ((input.pullbackDefinition73AtomBranchPresentation presentation).updateOutgoingAllEdgePhase
          phases outgoing) input.deletion.secondReplacement :=
      (input.deletion.upperRepresentativePhaseTransport_secondReplacement _).symm
    _ = presentation.updateOutgoingAllEdgePhase
        (input.deletion.upperRepresentativePhaseTransport phases) outgoing
          input.deletion.secondReplacement := by
      rw [input.upperRepresentativePhaseTransport_updateOutgoingAllEdgePhase
        phases outgoing presentation]
    _ = input.deletion.upperRepresentativePhaseTransport phases
        input.deletion.secondReplacement :=
      presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
        input.deletionTarget_wellFormed.linePathWellFormed
        (input.deletion.upperRepresentativePhaseTransport phases) outgoing
        input.deletion.secondReplacement
        input.toRetaggedSmallestOAtomRemovalInput.secondReplacement_isBottomEnd
    _ = phases input.deletion.site.second.upper :=
      input.deletion.upperRepresentativePhaseTransport_secondReplacement phases

/-- The actual removed head boundary consists of its original time followed
by the two ordered original upper-edge phases. -/
def headBoundary {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    ℝ × (PhasePoint d × PhasePoint d) :=
  (state.2 input.currentAtom,
    (state.1 input.firstUpperIntegrationEdge.1,
      state.1 input.secondUpperIntegrationEdge.1))

/-- Every retained original-source state update preserves all three actual
head-boundary coordinates together. This is a deterministic coordinate law. -/
theorem headBoundary_pullback_updateAllEdgePhaseTimeState
    {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (localOutput : (PhasePoint d × PhasePoint d) × ℝ)
    {atom : input.deletionTarget.incidence.Atom}
    (presentation : input.deletionTarget.incidence.Definition73AtomBranchPresentation atom) :
    input.headBoundary
        ((input.pullbackDefinition73AtomBranchPresentation presentation).updateAllEdgePhaseTimeState
          state localOutput) = input.headBoundary state :=
  Prod.ext
    (input.pullback_updateAllEdgePhaseTimeState_currentAtom_time state localOutput presentation)
    (Prod.ext
      (input.pullback_updateOutgoingAllEdgePhase_firstHeadUpper state.1 localOutput.1 presentation)
      (input.pullback_updateOutgoingAllEdgePhase_secondHeadUpper state.1 localOutput.1 presentation))

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
