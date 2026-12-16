module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFocusCrossings

/-!
# Same upper MAINUD trace crossing loss and recorded anchor charges

Upper Two cleanup retains the whole lower carrier. Sum the actual focus
charges over the recorded phases and original anchors. Every crossing
identity affected by lower deletion is covered by a phase loss, and the
chronological list and anchor list are those of the supplied execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem cleanup_retains_outside
    {S A T B : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudUpperCleanupTrace S A steps T B) : S \ A ⊆ T := by
  induction trace with
  | nil terminal => exact Finset.sdiff_subset
  | @cons S A T B rest p member two tail ih =>
      intro a present
      obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp present
      have notCut : a ∉ ({p} : Finset M.Atom) := by
        intro cut
        exact outside ((Finset.mem_singleton.mp cut).symm ▸ member)
      exact ih (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨alive, notCut⟩,
        fun lower => outside (Finset.mem_sdiff.mp lower).1⟩)

/-- Sum original crossing losses on the same complete upper trace, with
four per actual 33 piece and twice the recorded degree-four anchors. -/
theorem p1218_mainud_upperTrace_crossing_charge
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {origin U : M.proposition1217UD}
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    (upper : U.upper ⊆ origin.upper) (lower : U.lower ⊆ origin.lower)
    {E : Finset M.Edge} (connections : ∀ e ∈ E, M.proposition1217IsUDConnection origin e)
    {hbond : M.BondOrientationWellFormed} {T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    {anchors : List (Finset M.Atom × M.Atom)}
    (trace : M.proposition1218MainudUpperTrace hbond origin U steps T anchors) :
    ((U.lower \ T).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
      4 * steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) := by
  classical
  have lowerOutside (V : M.proposition1217UD) : V.lower ⊆ V.state \ V.upper := by
    intro a lower
    exact Finset.mem_sdiff.mpr ⟨proposition1217_lower_subset_state V lower,
      fun upper => Finset.disjoint_left.mp V.disjoint_parts upper lower⟩
  induction trace with
  | done cleanup empty =>
      have kept := (lowerOutside _).trans (cleanup_retains_outside cleanup)
      rw [Finset.sdiff_eq_empty_iff_subset.mpr kept]
      simp only [Finset.biUnion_empty, Finset.card_empty]
      exact Nat.zero_le _
  | @phase U mid after T n head sweep rest anchors inside cleanup anchor lowest focus afterInside tail ih =>
      have kept : U.lower ⊆ mid := (lowerOutside U).trans (cleanup_retains_outside cleanup)
      let V := U.restrict mid inside
      have vLower : V.lower = U.lower := Finset.inter_eq_left.mpr kept
      have focusBound := p1218_mainud_focusTrace_crossing_charge path acyclic regular noTwo top bottom
        noReverse (Finset.inter_subset_left.trans upper) (Finset.inter_subset_left.trans lower)
        connections anchor focus
      have focusCarrier : (V.lower ∩ mid) = U.lower := by
        rw [vLower, Finset.inter_eq_left.mpr kept]
      change (((V.lower ∩ mid) \ after).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
        4 * sweep.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          2 * (if n ∈ mid ∧ M.degreeIn mid n = 4 then 1 else 0) at focusBound
      rw [focusCarrier] at focusBound
      have alive := (Finset.mem_inter.mp anchor).2
      simp only [alive, true_and] at focusBound
      have tailBound := ih (Finset.inter_subset_left.trans upper) (Finset.inter_subset_left.trans lower)
      have cover : (U.lower \ T).biUnion (M.proposition1218UDConnectionsThrough E) ⊆
          (U.lower \ after).biUnion (M.proposition1218UDConnectionsThrough E) ∪
            ((U.lower ∩ after) \ T).biUnion (M.proposition1218UDConnectionsThrough E) := by
        intro e member
        obtain ⟨a, removed, through⟩ := Finset.mem_biUnion.mp member
        obtain ⟨initial, absent⟩ := Finset.mem_sdiff.mp removed
        by_cases present : a ∈ after
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨initial, present⟩, absent⟩, through⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨a, Finset.mem_sdiff.mpr ⟨initial, present⟩, through⟩)
      have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      change (((U.lower ∩ after) \ T).biUnion (M.proposition1218UDConnectionsThrough E)).card ≤
        4 * rest.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          2 * anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) at tailBound
      rw [List.countP_append, List.countP_append, List.countP_cons]
      simp only [decide_eq_true_eq]
      omega

end Boltzmann.Molecule.RawIncidence
