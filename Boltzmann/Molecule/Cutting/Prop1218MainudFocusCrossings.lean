module

public import Boltzmann.Molecule.Cutting.Prop1218MainudCycleCrossings

/-!
# Same-focus crossing charge with the original single anchor exception

Read the supplied highest-selection focus trace. Every nonanchor has
degree at most three, and after the first cycle the anchor is absent.
Thus the local crossing charges sum with at most twice the one original
degree-four anchor exception, on the same chronological execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The recorded focus sweep affects at most four original crossings per
actual 33 piece plus twice its single original degree-four anchor charge. -/
theorem p1218_mainud_focusTrace_crossing_charge
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {origin base : M.proposition1217UD}
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (upper : base.upper ⊆ origin.upper) (lower : base.lower ⊆ origin.lower)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection origin e)
    {hbond : M.BondOrientationWellFormed} {n : M.Atom} (anchor : n ∈ base.upper)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudFocusTrace hbond base n S steps T) :
    (((base.lower ∩ S) \ T).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
      4 * steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (if n ∈ S ∧ M.degreeIn S n = 4 then 1 else 0) := by
  classical
  have baseNoReverse : ∀ a ∈ base.lower, ∀ b ∈ base.upper, ¬ M.Parent a b :=
    fun a ha b hb => noReverse a (lower ha) b (upper hb)
  induction trace with
  | nil empty =>
      rw [Finset.sdiff_eq_empty_iff_subset.mpr Finset.inter_subset_right]
      simp only [Finset.biUnion_empty, Finset.card_empty]
      exact Nat.zero_le _
  | @cons S mid T p head rest inside highest cycle tail ih =>
      have localBound := p1218_mainud_localTrace_crossing_charge path acyclic regular noTwo top
        noReverse connections (Finset.inter_subset_left.trans lower) cycle
      obtain ⟨subset, removedUpper, _⟩ := p1218_mainud_localTrace_geometry cycle
      have missing : n ∉ mid := by
        intro alive
        have equal := p1218_mainud_highest_eq_anchor_of_alive anchor (subset alive) highest
        have atUpper : n ∈ (base.restrict S inside).upper ∩ mid :=
          Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨anchor, subset alive⟩, alive⟩
        rw [removedUpper] at atUpper
        exact (Finset.mem_sdiff.mp atUpper).2 (Finset.mem_singleton.mpr equal.symm)
      have headCharge : (if M.degreeIn S p = 4 then 1 else 0) ≤
          (if n ∈ S ∧ M.degreeIn S n = 4 then 1 else 0) := by
        by_cases equal : p = n
        · subst p
          have alive := (Finset.mem_inter.mp highest.1).2
          simp only [alive, true_and]
          exact le_rfl
        · have degree := p1218_mainud_highest_nonanchor_degree_le_three path top bottom
            baseNoReverse equal highest
          have notFour : M.degreeIn S p ≠ 4 := by omega
          simp only [ite_eq_right notFour]
          exact Nat.zero_le _
      have tailCharge : (if n ∈ mid ∧ M.degreeIn mid n = 4 then 1 else 0) = 0 := by
        simp only [missing, false_and, ite_false]
      rw [tailCharge] at ih
      have cover : ((base.lower ∩ S) \ T).biUnion (M.proposition1218UDConnectionsThrough E) ⊆
          ((base.lower ∩ S) \ mid).biUnion (M.proposition1218UDConnectionsThrough E) ∪
            ((base.lower ∩ mid) \ T).biUnion (M.proposition1218UDConnectionsThrough E) := by
        intro e member
        obtain ⟨a, removed, through⟩ := Finset.mem_biUnion.mp member
        obtain ⟨initial, absent⟩ := Finset.mem_sdiff.mp removed
        by_cases present : a ∈ mid
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp initial).1, present⟩, absent⟩, through⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨initial, present⟩, through⟩)
      have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      change (((base.lower ∩ S) \ mid).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
        4 * head.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          2 * (if M.degreeIn S p = 4 then 1 else 0) at localBound
      rw [List.countP_append]
      omega

end Boltzmann.Molecule.RawIncidence
