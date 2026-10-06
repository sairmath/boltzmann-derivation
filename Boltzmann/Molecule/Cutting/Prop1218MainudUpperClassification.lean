module

public import Boltzmann.Molecule.Cutting.Prop1218MainudTraceSelection

/-!
# Every 33B of the complete actual MAINUD upper loop lies in lower

The original no-top condition is read through each recorded cleanup.
The particular recorded lowest anchor supplies its initial MONO regions;
the same recorded focus sweep preserves them and classifies its mixed
pairs as 33A. Induction over the outer execution retains these facts on
exactly its next upper/lower partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem cleanup_no_thirtyThreeB
    {S A T B : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudUpperCleanupTrace S A steps T B) :
    ∀ sa ∈ steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 := by
  induction trace with
  | nil terminal => simp
  | cons member two tail ih =>
      intro sa present shape
      rcases List.mem_cons.mp present with rfl | present
      · exact M.false_of_pieceIsSinglePair
          (show M.PieceIsSingleOfDegree _ _ (M.pieceDegree _ _ _) from ⟨_, rfl, rfl⟩)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree shape.1)
      · exact ih sa present shape

/-- All 33B pieces of any actual MAINUD upper execution are entirely in
its original lower carrier. Every intermediate initial focus condition is
proved from that execution's recorded cleanup and original lowest rule;
no MONO endpoints or classified-output hypotheses are assumed. -/
theorem p1218_mainud_upperTrace_thirtyThreeB_lower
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
    ∀ sa ∈ steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower := by
  induction trace with
  | done cleanup empty =>
      intro sa member shape
      exact False.elim (cleanup_no_thirtyThreeB cleanup sa member shape)
  | @phase U mid after T n head sweep rest anchors inside cleanup anchor lowest focus afterInside tail ih =>
      let V := U.restrict mid inside
      obtain ⟨_, _, middleTop, middleDegrees⟩ := p1218_mainud_cleanupTrace_geometry
        path acyclic regular noTwo top bottom cleanup (proposition1217_upper_subset_state U) noTop
      obtain ⟨full, initialBottom, initialTop⟩ := p1218_mainud_chosen_anchor_geometry
        top bottom origin V middleDegrees middleTop lowest
      obtain ⟨afterSubset, afterTop, classified⟩ :=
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
      have restClass := ih (afterInside.trans source) (Finset.inter_subset_left.trans upper)
        (Finset.inter_subset_left.trans lower) afterTop
      intro sa member shape
      rcases List.mem_append.mp member with before | last
      · rcases List.mem_append.mp before with first | middle
        · exact False.elim (cleanup_no_thirtyThreeB cleanup sa first shape)
        · exact (classified sa middle shape).trans Finset.inter_subset_left
      · exact (restClass sa last shape).trans Finset.inter_subset_left

end Boltzmann.Molecule.RawIncidence
