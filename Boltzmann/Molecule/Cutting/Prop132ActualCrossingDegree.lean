module

public import Boltzmann.Molecule.Cutting.Prop132FocusCutHistory
public import Boltzmann.Molecule.Cutting.Prop132FocusStepGeometry

/-!
# Crossing degree on every step of the same original upper phase

The literal trace chooses its recorded anchor first. Its canonical degree
range handles that first step. For later steps, replayed local geometry
and actual deletion history discharge every input of the source forest
argument. No selected-degree premise or per-output certificate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Each actual phase step has its literal partition, prescribed source
cut and lower boundary geometry. If its upper atom lies on a currently
intact crossing, its degree is at least three, including both C and O. -/
theorem p132_actual_phase_crossing_degree
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source base : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond base)
    (sourceUpper : base.upper ⊆ source.upper)
    (sourceLower : base.lower = source.lower ∩ base.state)
    {n : M.Atom} (anchor : n ∈ base.upper)
    (choice : if (M.proposition132UpperCandidates base).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates base) n else M.IsLowestIn base.upper n)
    {T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) base.state steps T) :
    ∀ sa ∈ steps, ∃ (V : M.proposition1217UD) (m : M.Atom),
      V.state = sa.1 ∧ V.state ⊆ base.state ∧
      V.upper = base.upper ∩ V.state ∧ V.lower = base.lower ∩ V.state ∧
      m ∈ V.upper ∧ M.proposition132UpperCut source V.state m sa.2 ∧
      (∀ a ∈ V.lower, ∀ b ∈ V.upper, ¬ M.Parent a b) ∧
      M.NoCBottomFixedEndIn V.state V.lower ∧
      ∀ x ∈ V.lower, ∀ e : M.Edge, M.SegmentIntact V.state e →
        m ∈ M.segmentAtoms e → x ∈ M.segmentAtoms e → 3 ≤ M.degreeIn V.state m := by
  classical
  have removed := (p132_focus_trace_removed_upper sourceUpper trace).2
  cases trace with
  | nil _ => intro sa member; simp at member
  | @cons _ _ B m rest highest cut tail =>
      have equal : m = n := p1218_mainud_highest_eq_anchor_of_alive anchor
        (proposition1217_upper_subset_state base anchor) highest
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
      intro sa member
      rcases List.mem_cons.mp member with equal | later
      · subst sa
        refine ⟨base, n, rfl, Finset.Subset.refl _,
          (Finset.inter_eq_left.mpr (proposition1217_upper_subset_state base)).symm,
          (Finset.inter_eq_left.mpr (proposition1217_lower_subset_state base)).symm,
          anchor, cut, canonical.1.2.2.2.2, canonical.2.2, ?_⟩
        intro x lower e intact onN onX
        rcases p132_canonical_upper_degrees path acyclic regular top bottom canonical n anchor with three | four
        · omega
        · omega
      · obtain ⟨V, state, subset, upper, lower, inv, m, highestV, cutV⟩ :=
          tail.step_geometry path acyclic regular noTwo top bottom next rfl nextLower nextReverse nextInv sa later
        have vSubset : V.state ⊆ base.state := subset.trans Finset.sdiff_subset
        have vUpper : V.upper = base.upper ∩ V.state := by
          rw [upper]
          change (base.upper ∩ next.state) ∩ V.state = base.upper ∩ V.state
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
        have vLower : V.lower = base.lower ∩ V.state := by
          rw [lower]
          change (base.lower ∩ next.state) ∩ V.state = base.lower ∩ V.state
          rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
        have mUpper := inv.focus_subset highestV.1
        refine ⟨V, m, state, vSubset, vUpper, vLower, mUpper, cutV, ?_, inv.lowerNoBottom, ?_⟩
        · intro a ha b hb
          rw [vLower] at ha
          rw [vUpper] at hb
          exact canonical.1.2.2.2.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        · intro x xLower e intact onM onX
          have different : x ≠ m := fun equal =>
            Finset.disjoint_left.mp V.disjoint_parts (equal ▸ mUpper) xLower
          have mOriginal : m ∈ base.upper := by rw [vUpper] at mUpper; exact (Finset.mem_inter.mp mUpper).1
          have removedV : base.upper \ V.state ⊆ M.proposition132UpperFocus base n := by
            rw [state]
            exact removed sa (List.mem_cons_of_mem _ later)
          exact p132_focus_crossing_degree_ge_three path acyclic regular noTwo top bottom hbond
            canonical.1.1 canonical.1.2.2.2.2 canonical.2.1 vSubset anchor removedV mOriginal different
            (inv.noBottom.mono (Finset.singleton_subset_iff.mpr highestV.1)) intact onM onX

end Boltzmann.Molecule.RawIncidence
