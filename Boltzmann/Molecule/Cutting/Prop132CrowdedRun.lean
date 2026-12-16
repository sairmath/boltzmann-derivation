module

public import Boltzmann.Molecule.Cutting.Prop132CrowdedSegments
public import Boltzmann.Molecule.Cutting.Prop1218StageOneRun

/-!
# Definition 13.1(1): elementary original run for the actual crowded trace

Replay the recorded singleton choices in their exact chronological states.
The original lower two-connection geometry proves the elementary shape of
every singleton, including choices after earlier segments have been broken.
The generated terminal trace and this run use the same list of choices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Chronological source states and singleton cuts of the recorded choices. -/
def proposition132CrowdedCutSteps (M : RawIncidence) (S : Finset M.Atom) :
    List (M.Edge × M.Atom) → List (Finset M.Atom × Finset M.Atom)
  | [] => []
  | action :: tail => (S, {action.2}) :: M.proposition132CrowdedCutSteps (S \ {action.2}) tail

private theorem cutSteps_length (S : Finset M.Atom) (actions : List (M.Edge × M.Atom)) :
    (M.proposition132CrowdedCutSteps S actions).length = actions.length := by
  induction actions generalizing S with
  | nil => rfl
  | cons action tail ih => simp only [proposition132CrowdedCutSteps, List.length_cons, ih]

/-- Replay any actual crowded trace after an arbitrary already cut prefix
of the original source selection. Elementary shape is proved at each step,
using the invariant of that same prefix. -/
theorem proposition132CrowdedTrace.original_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U)
    {S T : Finset M.Atom} {A : ℝ} {actions : List (M.Edge × M.Atom)}
    (trace : M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U) A S actions T) :
    ∀ done : Finset M.Atom, done ⊆ M.proposition132LowerTwoConnections U → S = U.state \ done →
      ∃ R : M.proposition1217Run, R.start = S ∧ R.remaining = T ∧
        R.steps = M.proposition132CrowdedCutSteps S actions := by
  classical
  induction trace with
  | nil S =>
      intro _ _ _
      exact ⟨M.p1218_emptyRun S, rfl, rfl, rfl⟩
  | @cut S T tail e n intact _ selected onSegment rest ih =>
      intro done doneSelected state
      have nextSelected : insert n done ⊆ M.proposition132LowerTwoConnections U :=
        Finset.insert_subset_iff.mpr ⟨selected, doneSelected⟩
      have nextState : S \ {n} = U.state \ insert n done := by
        rw [state]
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]
        tauto
      obtain ⟨R, start, remaining, steps⟩ := ih (insert n done) nextSelected nextState
      have current := inv.afterFreeCutLowerTwoConnections path noTwo top doneSelected
      have member := intact onSegment
      have elementary : M.PieceIsElementary S {n} := by
        rw [state]
        exact current.singleton_elementary path acyclic regular top bottom
          (show n ∈ U.state \ done from state ▸ member)
      refine ⟨M.p1218_prependSingleton S n R start member elementary, rfl,
        (p1218_prependSingleton_remaining S n R start member elementary).trans remaining, ?_⟩
      change (S, {n}) :: R.steps = (S, {n}) :: M.proposition132CrowdedCutSteps (S \ {n}) tail
      rw [steps]

/-- The literal crowded preprocessing produces an original elementary run,
its exact retained UD partition, both geometric invariants and the terminal
segment threshold, all from the initial source geometry. -/
theorem p132_crowded_original_run_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U)
    (A : ℝ) (positive : 0 < A) :
    ∃ (actions : List (M.Edge × M.Atom)) (R : M.proposition1217Run) (W : M.proposition1217UD),
      M.proposition132CrowdedTrace (M.proposition132LowerTwoConnections U) A U.state actions W.state ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = M.proposition132CrowdedCutSteps U.state actions ∧
      W.state = U.state \ (actions.map Prod.snd).toFinset ∧
      W.upper = U.upper ∩ W.state ∧ W.lower = U.lower ∩ W.state ∧
      M.proposition1218StageOneInvariant hbond W ∧
      (∀ e : M.Edge, M.SegmentIntact W.state e →
        (((M.proposition132LowerTwoConnections U) ∩ M.segmentAtoms e).card : ℝ) < A) ∧
      R.fourCount ≤ actions.length ∧ actions.length ≤ (M.proposition132LowerTwoConnections U).card := by
  classical
  obtain ⟨actions, T, trace, terminal⟩ :=
    p132_crowded_segments_exists_terminal (M.proposition132LowerTwoConnections U) A positive U.state
  obtain ⟨R, start, remaining, steps⟩ :=
    trace.original_run path acyclic regular top bottom noTwo U inv ∅
      (Finset.empty_subset _) (by simp only [Finset.sdiff_empty])
  let W := U.afterFreeCut (actions.map Prod.snd).toFinset
  have wState : T = W.state := trace.remaining_eq
  have finalInv := inv.afterFreeCutLowerTwoConnections path noTwo top trace.cuts_subset.1
  refine ⟨actions, R, W, wState ▸ trace, start, remaining.trans wState, steps,
    rfl, rfl, rfl, finalInv, wState ▸ terminal, ?_, trace.length_le⟩
  have count := p1218_run_fourCount_le_length R
  rwa [steps, cutSteps_length] at count

end Boltzmann.Molecule.RawIncidence
