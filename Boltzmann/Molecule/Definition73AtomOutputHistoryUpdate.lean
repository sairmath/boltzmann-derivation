module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates

/-!
# Exact atom-output history update coordinates

Locked source: arXiv:2408.07818v3, Definition 7.3 and the local update
in Proposition 7.5, printed pages 64--67. Writing one actual atom's ordered
output pair and time into the shared all-edge state changes precisely that
atom's entry in the exact output-history chart. Every actual bottom phase,
including empty ends, and every other atom's output/time entry is retained.

The inverse chart gives the converse commuting square on arbitrary history
data. Both identities use the original path certificate and literal branch
presentations, with no schedule, regular-contact, diameter, or dimension
restriction. No independent incoming phase is introduced. These are exact
representation identities, not kernel conjugacy, a history-measure identity,
a chronological restriction, or identification of the global Delta product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The exact history chart converts the actual shared-edge/time write into
one function update on the actual atom carrier, preserving all bottom phases. -/
theorem definition73AtomOutputHistoryMeasurableEquiv_update
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (localOutput : Definition73LocalPhaseTimeOutput d) :
    definition73AtomOutputHistoryMeasurableEquiv hpath presentations
        ((presentations atom).updateAllEdgePhaseTimeState state localOutput) =
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).1,
        Function.update
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2
          atom localOutput) := by
  simp only [definition73AtomOutputHistoryMeasurableEquiv_apply]
  apply Prod.ext
  · funext bottom
    exact (presentations atom).updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath state.1 localOutput.1 bottom.1 bottom.2
  · funext other
    change (presentations other).kernelOutputCoordinates
        ((presentations atom).updateAllEdgePhaseTimeState state localOutput) =
      Function.update (fun current ↦ (presentations current).kernelOutputCoordinates state)
        atom localOutput other
    by_cases hsame : other = atom
    · subst other
      rw [Function.update_self]
      exact Prod.ext
        ((presentations atom).updateAllEdgePhaseTimeState_outgoingPhasePair
          hpath state localOutput)
        ((presentations atom).updateAllEdgePhaseTimeState_time_self state localOutput)
    · rw [Function.update_of_ne hsame]
      exact RawIncidence.definition73KernelOutputCoordinates_updateState_of_ne
        hpath presentations (Ne.symm hsame) state localOutput

/-- Reconstructing an updated history is exactly the actual state update
of its reconstruction, on the complete original edge and atom-time carriers. -/
theorem definition73AtomOutputHistoryMeasurableEquiv_symm_update
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d))
    (localOutput : Definition73LocalPhaseTimeOutput d) :
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (history.1, Function.update history.2 atom localOutput) =
      (presentations atom).updateAllEdgePhaseTimeState
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)
        localOutput := by
  apply (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).injective
  rw [(definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply,
    definition73AtomOutputHistoryMeasurableEquiv_update,
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply]

end

end Boltzmann.Molecule
