module

public import Boltzmann.Molecule.Cutting.Prop132UpperFocusRun

/-!
# Replaying the actual geometry at every original focus step

The preferred-lowest rule proves strict-focus degree four for the anchor
actually recorded in a trace. After the anchor, the existing cut
preservation theorem propagates local geometry to every recorded whole
state, retaining literal upper and lower carrier restrictions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The recorded preferred-lowest anchor, rather than a new existential
choice, has degree-four strict descendants in its actual live focus. -/
theorem p132_upper_choice_strict_focus_four
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U) {n : M.Atom}
    (choice : if (M.proposition132UpperCandidates U).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates U) n else M.IsLowestIn U.upper n) :
    ∀ m ∈ M.proposition132UpperFocus U n \ {n}, M.degreeIn U.state m = 4 := by
  intro m member
  obtain ⟨inFocus, notAnchor⟩ := Finset.mem_sdiff.mp member
  obtain ⟨upper, live⟩ := Finset.mem_inter.mp inFocus
  rcases p132_canonical_upper_degrees path acyclic regular top bottom canonical m upper with three | four
  · have selected : m ∈ M.proposition132UpperCandidates U := Finset.mem_filter.mpr ⟨upper, three⟩
    have nonempty : (M.proposition132UpperCandidates U).Nonempty := ⟨m, selected⟩
    rw [ite_eq_left nonempty] at choice
    have chain := (Finset.mem_filter.mp live).2
    have strict := (Relation.reflTransGen_iff_eq_or_transGen.mp chain).resolve_left
      (fun equal => notAnchor (Finset.mem_singleton.mpr equal))
    exact False.elim (choice.2 m selected (p1218_precedes_of_liveDown strict))
  · exact four

/-- Every recorded tail step has the actual inherited phase geometry and
literal surviving carriers. The invariant is replayed through each legal
cut, not supplied independently at the selected output state. -/
theorem proposition132UpperFocusTrace.step_geometry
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
      ∀ sa ∈ steps, ∃ V : M.proposition1217UD,
        V.state = sa.1 ∧ V.state ⊆ U.state ∧
        V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
        M.proposition132UpperPhaseGeometry V (F ∩ V.state) ∧
        ∃ m, M.IsHighestIn (F ∩ V.state) m ∧ M.proposition132UpperCut source V.state m sa.2 := by
  classical
  induction trace with
  | nil _ => intro U state lower noReverse inv sa member; simp at member
  | @cons S T B m steps highest cut tail ih =>
      intro U state lower noReverse inv sa member
      have highestU : M.IsHighestIn (F ∩ U.state) m := by rwa [state]
      have cutU : M.proposition132UpperCut source U.state m B := by rwa [state]
      rcases List.mem_cons.mp member with equal | rest
      · subst sa
        exact ⟨U, state, Finset.Subset.refl _,
          (Finset.inter_eq_left.mpr (proposition1217_upper_subset_state U)).symm,
          (Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U)).symm,
          inv, m, highestU, cutU⟩
      · let next := U.afterFreeCut B
        have nextState : next.state = S \ B := by
          change U.state \ B = S \ B
          rw [state]
        have nextLower : next.lower = source.lower ∩ next.state := by
          change U.lower ∩ (U.state \ B) = source.lower ∩ (U.state \ B)
          rw [lower, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        have nextReverse : ∀ a ∈ next.lower, ∀ b ∈ next.upper, ¬ M.Parent a b :=
          fun a ha b hb => noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        have nextInv := inv.after_upper_cut path acyclic regular noTwo top bottom lower noReverse highestU cutU
        rw [p1218_phase_inter_cut] at nextInv
        obtain ⟨V, vState, subset, upper, lower, vInv, selected⟩ :=
          ih next nextState nextLower nextReverse nextInv sa rest
        refine ⟨V, vState, subset.trans Finset.sdiff_subset, ?_, ?_, vInv, selected⟩
        · rw [upper]
          change (U.upper ∩ next.state) ∩ V.state = U.upper ∩ V.state
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
        · rw [lower]
          change (U.lower ∩ next.state) ∩ V.state = U.lower ∩ V.state
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]

end Boltzmann.Molecule.RawIncidence
