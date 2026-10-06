module

public import Boltzmann.Molecule.Cutting.Prop1218MainudX1Components

/-!
# Actual MAINUD anchors retain their source states and strict chronology

Read the same outer trace without constructing any new execution. Every
recorded anchor has its actual cleaned UD partition, degree-three/four
upper carrier and original lowest rule. Earlier anchors are absent from
every later recorded state because their frozen focus has been exhausted.
These are the source facts needed for the original component injections.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A literal frozen-focus trace stops only when that original focus is
empty in its actual last state. -/
theorem p1218_mainud_focusTrace_exhausted
    {hbond : M.BondOrientationWellFormed} {base : M.proposition1217UD} {n : M.Atom}
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudFocusTrace hbond base n S steps T) :
    M.proposition1218MainudFocus base n ∩ T = ∅ := by
  induction trace with
  | nil empty => exact empty
  | cons inside highest cycle tail ih => exact ih

/-- Every actual recorded anchor keeps the precise source partition and
lowest rule, and every earlier anchor is missing from every later state.
The statement contains no component assignment or numerical charge. -/
theorem p1218_mainud_anchorTrace_sources
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {origin U : M.proposition1217UD}
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    {anchors : List (Finset M.Atom × M.Atom)}
    (trace : M.proposition1218MainudUpperTrace hbond origin U steps T anchors)
    (source : U.state ⊆ origin.state)
    (upper : U.upper ⊆ origin.upper) (lower : U.lower ⊆ origin.lower)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    anchors.Pairwise (fun first last => first.2 ∉ last.1) ∧
      ∀ sa ∈ anchors, ∃ V : M.proposition1217UD,
        V.state = sa.1 ∧ V.state ⊆ U.state ∧ V.upper ⊆ U.upper ∧ V.lower ⊆ U.lower ∧
        sa.2 ∈ V.upper ∧
        (∀ a ∈ V.upper, M.degreeIn V.state a = 3 ∨ M.degreeIn V.state a = 4) ∧
        (if (M.proposition1218MainudCandidates origin V).Nonempty
          then M.IsLowestIn (M.proposition1218MainudCandidates origin V) sa.2
          else M.IsLowestIn V.upper sa.2) := by
  induction trace with
  | done cleanup empty => exact ⟨List.Pairwise.nil, by simp⟩
  | @phase U mid after T n head sweep rest anchors inside cleanup anchor lowest focus afterInside tail ih =>
      let V := U.restrict mid inside
      obtain ⟨_, _, middleTop, middleDegrees⟩ := p1218_mainud_cleanupTrace_geometry
        path acyclic regular noTwo top bottom cleanup (proposition1217_upper_subset_state U) noTop
      obtain ⟨full, initialBottom, initialTop⟩ := p1218_mainud_chosen_anchor_geometry
        top bottom origin V middleDegrees middleTop lowest
      obtain ⟨afterSubset, afterTop, _⟩ :=
        p1218_mainud_focusTrace_thirtyThreeB_lower path acyclic regular noTwo
          (inside.trans source) (Finset.inter_subset_left.trans upper)
          (Finset.inter_subset_left.trans lower) noReverse (fun a ha => (full a ha).2)
          focus (Finset.Subset.refl mid) (initialBottom.mono Finset.inter_subset_left)
          (initialTop.mono Finset.inter_subset_left)
      have nextUpper : V.upper ∩ after = U.upper ∩ after := by
        change (U.upper ∩ mid) ∩ after = U.upper ∩ after
        ext a
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, afterSubset h.2⟩, h.2⟩⟩
      rw [nextUpper] at afterTop
      obtain ⟨ordered, sources⟩ := ih (afterInside.trans source)
        (Finset.inter_subset_left.trans upper) (Finset.inter_subset_left.trans lower) afterTop
      have nFocus : n ∈ M.proposition1218MainudFocus V n :=
        Finset.mem_inter.mpr ⟨anchor, Finset.mem_filter.mpr
          ⟨proposition1217_upper_subset_state V anchor, Relation.ReflTransGen.refl⟩⟩
      have exhausted := p1218_mainud_focusTrace_exhausted focus
      have gone : n ∉ after := by
        intro alive
        have impossible := Finset.mem_inter.mpr ⟨nFocus, alive⟩
        rw [exhausted] at impossible
        exact Finset.notMem_empty n impossible
      refine ⟨List.pairwise_cons.mpr ⟨?_, ordered⟩, ?_⟩
      · intro sa member alive
        obtain ⟨W, state, stateSubset, _, _, _, _, _⟩ := sources sa member
        exact gone (stateSubset (state.symm ▸ alive))
      · intro sa member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨V, rfl, inside, Finset.inter_subset_left, Finset.inter_subset_left,
            anchor, middleDegrees, lowest⟩
        · obtain ⟨W, state, stateSubset, upperSubset, lowerSubset, member, degrees, selected⟩ := sources sa member
          exact ⟨W, state, stateSubset.trans afterInside, upperSubset.trans Finset.inter_subset_left,
            lowerSubset.trans Finset.inter_subset_left, member, degrees, selected⟩

end Boltzmann.Molecule.RawIncidence
