module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionLoop
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentDown

/-!
# Actual upper-region cuts remain in their original whole component

Surviving ov-neighbours cannot leave the original ordinary component.
Therefore every fixed-focus cut stays there. Original outside degrees are
unchanged while only that component is cut, so whole-state degree-two
cleanup also stays there. These facts extend to the entire region trace.
All other components remain present in the actual whole state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An actual upper sweep cuts only the original whole component containing
its frozen focus, and retains every current atom outside that component. -/
theorem p1218_stageFive_phaseTrace_component_local
    (path : M.LinePathWellFormed) {S₀ F S T : Finset M.Atom} {a : M.Atom}
    (focus : F ⊆ M.proposition1218StageTwoLowerComponent S₀ S₀ a)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFivePhaseTrace F S steps T) (subset : S ⊆ S₀) :
    (∀ sa ∈ steps, sa.2 ⊆ M.proposition1218StageTwoLowerComponent S₀ S₀ a) ∧
      T ⊆ S ∧ S \ M.proposition1218StageTwoLowerComponent S₀ S₀ a ⊆ T := by
  classical
  let U : M.proposition1217UD :=
    ⟨S₀, ∅, S₀, Finset.empty_union S₀, Finset.disjoint_empty_left S₀⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  induction trace with
  | nil _ => exact ⟨by simp, Finset.Subset.refl _, Finset.sdiff_subset⟩
  | @cons S T B steps step tail ih =>
      have inComponent : B ⊆ M.proposition1218StageTwoLowerComponent S₀ S₀ a := by
        cases step with
        | single highest _ =>
            exact Finset.singleton_subset_iff.mpr (focus (Finset.mem_inter.mp highest.1).1)
        | pair highest _ member _ _ adjacent =>
            have selected := focus (Finset.mem_inter.mp highest.1).1
            have partner := p1218_component_ovNeighbour path (U := U) noReverse subset
              selected (subset member) adjacent.symm
            exact Finset.insert_subset_iff.mpr ⟨selected, Finset.singleton_subset_iff.mpr partner⟩
      obtain ⟨cuts, finalSubset, keep⟩ := ih (Finset.sdiff_subset.trans subset)
      refine ⟨?_, finalSubset.trans Finset.sdiff_subset, ?_⟩
      · intro sa entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact inComponent
        · exact cuts sa entry
      · intro b member
        obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp member
        exact keep (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨alive, fun cut => outside (inComponent cut)⟩, outside⟩)

/-- Whole-state degree-two cleanup cannot touch a different original
component: its degrees retain their original non-two values. -/
theorem p1218_stageFive_cleanup_component_local
    (path : M.LinePathWellFormed) {S₀ A S T : Finset M.Atom} {a : M.Atom}
    (initialTerminal : ∀ n ∈ S₀, M.degreeIn S₀ n ≠ 2) (carrier : A ⊆ S₀)
    {cuts : List M.Atom} (trace : M.Section15MaintrDegreeTwoRun A S cuts T)
    (subset : S ⊆ S₀)
    (keep : S₀ \ M.proposition1218StageTwoLowerComponent S₀ S₀ a ⊆ S) :
    (∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts,
      sa.2 ⊆ M.proposition1218StageTwoLowerComponent S₀ S₀ a) ∧
      S₀ \ M.proposition1218StageTwoLowerComponent S₀ S₀ a ⊆ T := by
  classical
  let U : M.proposition1217UD :=
    ⟨S₀, ∅, S₀, Finset.empty_union S₀, Finset.disjoint_empty_left S₀⟩
  have noReverse : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  obtain ⟨localTrace, finalKeep⟩ := p1218_component_cleanup_local
    (fun smaller retained _ outside => p1218_component_outside_degree path (U := U)
      noReverse smaller retained outside) initialTerminal carrier trace subset keep
  exact ⟨p1218_component_cleanup_cuts localTrace, finalKeep⟩

/-- Every successive phase and its cleanup stays in the same original
component containing A. No outside component is discarded or altered. -/
theorem p1218_stageFive_regionTrace_component_local
    (path : M.LinePathWellFormed) {S₀ A S T : Finset M.Atom} {a : M.Atom}
    (region : A ⊆ M.proposition1218StageTwoLowerComponent S₀ S₀ a)
    (initialTerminal : ∀ n ∈ S₀, M.degreeIn S₀ n ≠ 2)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageFiveRegionTrace S₀ A S steps T)
    (keep : S₀ \ M.proposition1218StageTwoLowerComponent S₀ S₀ a ⊆ S) :
    (∀ sa ∈ steps, sa.2 ⊆ M.proposition1218StageTwoLowerComponent S₀ S₀ a) ∧
      T ⊆ S ∧ S₀ \ M.proposition1218StageTwoLowerComponent S₀ S₀ a ⊆ T := by
  induction trace with
  | nil _ => exact ⟨by simp, Finset.Subset.refl _, keep⟩
  | @cons S mid next T B n phaseSteps rest cuts subset _ _ _ focus _ _ _ sweep _ cleanup _ _ ih =>
      have inComponent := focus.trans (Finset.inter_subset_left.trans region)
      obtain ⟨phaseCuts, midSubset, midKeep⟩ :=
        p1218_stageFive_phaseTrace_component_local path inComponent sweep subset
      have keepMid : S₀ \ M.proposition1218StageTwoLowerComponent S₀ S₀ a ⊆ mid := by
        intro b member
        exact midKeep (Finset.mem_sdiff.mpr ⟨keep member, (Finset.mem_sdiff.mp member).2⟩)
      obtain ⟨cleanCuts, keepNext⟩ := p1218_stageFive_cleanup_component_local path
        initialTerminal (midSubset.trans subset) cleanup (midSubset.trans subset) keepMid
      obtain ⟨restCuts, finalSubset, finalKeep⟩ := ih keepNext
      refine ⟨?_, finalSubset.trans (cleanup.remaining_subset.trans midSubset), finalKeep⟩
      intro sa entry
      rcases List.mem_append.mp entry with entry | entry
      · rcases List.mem_append.mp entry with entry | entry
        · exact phaseCuts sa entry
        · exact cleanCuts sa entry
      · exact restCuts sa entry

end Boltzmann.Molecule.RawIncidence
