module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseActions
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionLoop

/-!
# Actions on the same complete upper region trace

The recorded degree-two cleanup has only Two pieces by the existing upper
replay theorem. Combining its literal actions with the actual phase actions
propagates global no-C-top and supplies the original region action list.
No execution choices, degree bounds or counts are supplied as outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Literal cleanup steps give cleanup actions on any containing carrier. -/
theorem p1218_degreeTwoTrace_regionActions
    {L A C S T : Finset M.Atom} {cuts : List M.Atom}
    (carrier : C ⊆ L) (trace : M.Section15MaintrDegreeTwoRun C S cuts T)
    (two : ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts, M.PieceIsTwo sa.1 sa.2) :
    ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts,
      M.proposition1218StageTwoRegionAction L A sa.1 sa.2 := by
  induction trace with
  | nil S => simp [proposition1218DegreeTwoSteps]
  | @cons S T n rest member degree tail ih =>
      have nextTwo : ∀ sa ∈ M.proposition1218DegreeTwoSteps (S \ {n}) rest,
          M.PieceIsTwo sa.1 sa.2 := by
        intro sa entry
        exact two sa (List.mem_cons_of_mem _ entry)
      intro sa entry
      change sa ∈ (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest at entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact .cleanup (Finset.mem_inter.mpr
          ⟨carrier (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩)
          degree (two (S, {n}) (List.mem_cons_self))
      · exact ih nextTwo sa entry

/-- Validate the given whole-upper cleanup and retain its original list. -/
theorem p1218_stageFive_cleanup_regionActions
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {L A S T : Finset M.Atom} {cuts : List M.Atom}
    (subset : S ⊆ L) (noTop : M.NoCTopFixedEndIn S S)
    (trace : M.Section15MaintrDegreeTwoRun S S cuts T) :
    (∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts,
      M.proposition1218StageTwoRegionAction L A sa.1 sa.2) ∧
      M.NoCTopFixedEndIn T T := by
  classical
  let U : M.proposition1217UD :=
    ⟨S, S, ∅, Finset.union_empty S, Finset.disjoint_empty_right S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro a member
    exact False.elim (Finset.notMem_empty a member)
  obtain ⟨R, _, _, steps, shapes, finalNoTop, _⟩ :=
    p1218_upperDegreeTwoRun_to_run_two path acyclic regular top bottom
      trace U rfl (Finset.inter_self S).symm noReverse noTop
  have two : ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts, M.PieceIsTwo sa.1 sa.2 := by
    simpa only [steps] using shapes
  refine ⟨p1218_degreeTwoTrace_regionActions subset trace two, ?_⟩
  simpa only [Finset.inter_eq_right.mpr trace.remaining_subset] using finalNoTop

/-- Every action is read from the given repeated upper phases and cleanup.
The terminal boundary invariant is propagated through that same trace. -/
theorem p1218_stageFive_regionTrace_actions
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S₀ A S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveRegionTrace S₀ A S steps T)
    (noTop : M.NoCTopFixedEndIn S S) :
    (∀ sa ∈ steps, M.proposition1218StageTwoRegionAction S₀ A sa.1 sa.2) ∧
      T ⊆ S ∧ M.NoCTopFixedEndIn T T := by
  classical
  induction trace with
  | nil _ => exact ⟨by simp, Finset.Subset.refl _, noTop⟩
  | @cons S mid next T B n phaseSteps rest cuts subset anchor degree _ focus fullFocus
      first head sweep _ cleanup _ tail ih =>
      obtain ⟨phaseActions, phaseSubset, phaseNoTop⟩ := p1218_stageFive_phase_regionActions
        path acyclic regular top bottom noTwo subset (Finset.mem_inter.mp anchor).1
        (Finset.mem_inter.mp anchor).2 (focus.trans Finset.inter_subset_left)
        noTop degree fullFocus first head sweep
      obtain ⟨cleanupActions, nextNoTop⟩ := p1218_stageFive_cleanup_regionActions
        (A := A) path acyclic regular top bottom (phaseSubset.trans subset) phaseNoTop cleanup
      obtain ⟨tailActions, tailSubset, finalNoTop⟩ := ih nextNoTop
      refine ⟨?_, tailSubset.trans (cleanup.remaining_subset.trans phaseSubset), finalNoTop⟩
      intro sa member
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · exact phaseActions sa member
        · exact cleanupActions sa member
      · exact tailActions sa member

/-- Terminal degree-two exclusion follows from each recorded cleanup. -/
theorem p1218_stageFive_regionTrace_terminal
    {S₀ A S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveRegionTrace S₀ A S steps T)
    (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    ∀ a ∈ T, M.degreeIn T a ≠ 2 := by
  induction trace with
  | nil _ => exact terminal
  | cons _ _ _ _ _ _ _ _ _ _ _ nextTerminal _ ih => exact ih nextTerminal

end Boltzmann.Molecule.RawIncidence
