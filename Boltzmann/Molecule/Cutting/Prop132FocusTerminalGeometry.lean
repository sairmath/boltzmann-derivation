module

public import Boltzmann.Molecule.Cutting.Prop132FocusStepGeometry

/-!
# Terminal geometry of the same actual frozen-focus trace

The terminal partition and invariant are replayed through the literal
trace. This recovers canonical boundary geometry at its actual endpoint,
so later whole-state cleanup can be analyzed without replacing the run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem ud_ext {U V : M.proposition1217UD}
    (state : U.state = V.state) (upper : U.upper = V.upper) (lower : U.lower = V.lower) : U = V := by
  cases U
  cases V
  cases state
  cases upper
  cases lower
  rfl

/-- The actual completed focus tail retains the local invariant and has
empty surviving focus on its literal final partition. -/
theorem proposition132UpperFocusTrace.terminal_geometry
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source : M.proposition1217UD} {F S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source F S steps T) :
    ∀ U : M.proposition1217UD, U.state = S →
      U.lower = source.lower ∩ U.state →
      (∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) →
      M.proposition132UpperPhaseGeometry U (F ∩ U.state) →
      ∃ V : M.proposition1217UD, V.state = T ∧ V.state ⊆ U.state ∧
        V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
        M.proposition132UpperPhaseGeometry V (F ∩ V.state) ∧ F ∩ V.state = ∅ := by
  classical
  induction trace with
  | nil empty =>
      intro U state _ _ inv
      exact ⟨U, state, Finset.Subset.refl _,
        (Finset.inter_eq_left.mpr (proposition1217_upper_subset_state U)).symm,
        (Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U)).symm,
        inv, by rwa [state]⟩
  | @cons S T B m steps highest cut tail ih =>
      intro U state lower noReverse inv
      have highestU : M.IsHighestIn (F ∩ U.state) m := by rwa [state]
      have cutU : M.proposition132UpperCut source U.state m B := by rwa [state]
      let next := U.afterFreeCut B
      have nextState : next.state = S \ B := by change U.state \ B = S \ B; rw [state]
      have nextLower : next.lower = source.lower ∩ next.state := by
        change U.lower ∩ (U.state \ B) = source.lower ∩ (U.state \ B)
        rw [lower, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
      have nextReverse : ∀ a ∈ next.lower, ∀ b ∈ next.upper, ¬ M.Parent a b :=
        fun a ha b hb => noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      have nextInv := inv.after_upper_cut path acyclic regular noTwo top bottom lower noReverse highestU cutU
      rw [p1218_phase_inter_cut] at nextInv
      obtain ⟨V, vState, subset, upper, lower, vInv, empty⟩ := ih next nextState nextLower nextReverse nextInv
      refine ⟨V, vState, subset.trans Finset.sdiff_subset, ?_, ?_, vInv, empty⟩
      · rw [upper]
        change (U.upper ∩ next.state) ∩ V.state = U.upper ∩ V.state
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
      · rw [lower]
        change (U.lower ∩ next.state) ∩ V.state = U.lower ∩ V.state
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]

/-- A complete actual phase restores the Stage 1 boundary invariant at
its recorded endpoint. This is proved for the supplied literal trace,
not by constructing a different execution with the same source. -/
theorem p132_actual_phase_terminal_invariant
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source base W : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond base)
    (sourceLower : base.lower = source.lower ∩ base.state)
    {n : M.Atom} (anchor : n ∈ base.upper)
    (choice : if (M.proposition132UpperCandidates base).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates base) n else M.IsLowestIn base.upper n)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) base.state steps W.state)
    (wUpper : W.upper = base.upper ∩ W.state) (wLower : W.lower = base.lower ∩ W.state) :
    W.state ⊆ base.state ∧ M.proposition1218StageOneInvariant hbond W := by
  classical
  have alive := proposition1217_upper_subset_state base anchor
  generalize terminalState : W.state = T at trace
  cases trace with
  | nil empty =>
      have member : n ∈ M.proposition132UpperFocus base n ∩ base.state :=
        Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨anchor,
          Finset.mem_filter.mpr ⟨alive, Relation.ReflTransGen.refl⟩⟩, alive⟩
      rw [empty] at member
      exact False.elim (Finset.notMem_empty n member)
  | @cons _ _ B m rest highest cut tail =>
      have equal : m = n := p1218_mainud_highest_eq_anchor_of_alive anchor alive highest
      subst m
      have full := p132_upper_choice_strict_focus_four path acyclic regular top bottom canonical choice
      have focusState : M.proposition132UpperFocus base n ⊆ base.state :=
        fun _ member => proposition1217_upper_subset_state base (Finset.mem_inter.mp member).1
      let next := base.afterFreeCut B
      have nextInv : M.proposition132UpperPhaseGeometry next
          (M.proposition132UpperFocus base n ∩ next.state) := by
        change M.proposition132UpperPhaseGeometry next
          (M.proposition132UpperFocus base n ∩ (base.state \ B))
        rw [p1218_phase_inter_cut_of_subset focusState]
        exact p132_phaseGeometry_after_first_cut path acyclic regular noTwo top bottom
          canonical sourceLower anchor full cut
      have nextLower : next.lower = source.lower ∩ next.state := by
        change base.lower ∩ (base.state \ B) = source.lower ∩ (base.state \ B)
        rw [sourceLower, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
      have nextReverse : ∀ a ∈ next.lower, ∀ b ∈ next.upper, ¬ M.Parent a b :=
        fun a ha b hb => canonical.1.2.2.2.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      obtain ⟨V, lastState, subset, upper, lower, inv, empty⟩ :=
        tail.terminal_geometry path acyclic regular noTwo top bottom next rfl nextLower nextReverse nextInv
      have state : V.state = W.state := lastState.trans terminalState.symm
      have vUpper : V.upper = base.upper ∩ V.state := by
        rw [upper]
        change (base.upper ∩ next.state) ∩ V.state = base.upper ∩ V.state
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
      have vLower : V.lower = base.lower ∩ V.state := by
        rw [lower]
        change (base.lower ∩ next.state) ∩ V.state = base.lower ∩ V.state
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
      have same : V = W := ud_ext state
        (vUpper.trans ((congrArg (fun S => base.upper ∩ S) state).trans wUpper.symm))
        (vLower.trans ((congrArg (fun S => base.lower ∩ S) state).trans wLower.symm))
      subst V
      have upperSubset : W.upper ⊆ base.upper := by rw [wUpper]; exact Finset.inter_subset_left
      have lowerSubset : W.lower ⊆ base.lower := by rw [wLower]; exact Finset.inter_subset_left
      have noTop : M.NoCTopFixedEndIn W.state W.upper := by simpa only [empty, Finset.sdiff_empty] using inv.noTop
      exact ⟨terminalState ▸ (subset.trans Finset.sdiff_subset : W.state ⊆ base.state),
        M.opt1_isForestIn_of_subset hbond upperSubset canonical.1.1,
        M.opt1_isForestIn_of_subset hbond lowerSubset canonical.1.2.1,
        fun a ha b hb => canonical.1.2.2.2.2 a (lowerSubset ha) b (upperSubset hb),
        noTop, inv.lowerNoBottom⟩

end Boltzmann.Molecule.RawIncidence
