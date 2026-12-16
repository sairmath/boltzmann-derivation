module

public import Boltzmann.Molecule.Cutting.Prop1218MainudTraceGeometry

/-!
# Every 33B in a genuine MAINUD focus sweep lies in lower

Literal repair traces contain only lower atoms. Any mixed upper/lower
pair in a local cycle has the original 33A shape by the fixed labels and
MONO geometry. The actual trace's deletion sets reproduce MONO at every
subsequent cycle, so this classification holds throughout the entire sweep.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem not_thirtyThree_singleton {S : Finset M.Atom} {p : M.Atom} :
    ¬ M.PieceIsThirtyThree S {p} := by
  intro shape
  exact M.false_of_pieceIsSinglePair
    (show M.PieceIsSingleOfDegree S {p} (M.pieceDegree S {p} p) from ⟨p, rfl, rfl⟩)
    (M.pieceIsPairOfDegree_of_pieceIsThirtyThree shape)

/-- The original 33A splitting test classifies every mixed pair of a
literal local cycle. Therefore any 33B piece of that same cycle is cut
entirely from its actual starting lower carrier. -/
theorem p1218_mainud_localTrace_thirtyThreeB_lower
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {F : Finset M.Atom}
    (avoid : ∀ a ∈ F, a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    (noTop : M.NoCTopFixedEndIn current.state (current.upper \ F))
    {p : M.Atom} {T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudLocalCycle hbond current p steps T) :
    ∀ sa ∈ steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ current.lower := by
  intro sa member shape
  cases trace with
  | two hp two noMarked =>
      obtain rfl := List.mem_singleton.mp member
      exact False.elim (not_thirtyThree_singleton shape.1)
  | repair cycle =>
      cases cycle with
      | single hp proper degree noMarked tail =>
          rcases List.mem_cons.mp member with rfl | member
          · exact False.elim (not_thirtyThree_singleton shape.1)
          · exact (p1218_lowerLayer_repairTrace_geometry tail).2.2.1 sa member
      | pair hp proper degree hq three near tail =>
          rcases List.mem_append.mp member with first | last
          · by_cases pThree : M.degreeIn current.state p = 3
            · simp only [ite_eq_left pThree] at first
              obtain rfl := List.mem_singleton.mp first
              exact False.elim (shape.2 (p1218_mainud_upper_pair_thirtyThreeA
                path acyclic regular noTwo source upper lower noReverse avoid noTop hp hq near pThree three))
            · simp only [ite_eq_right pThree] at first
              rcases List.mem_cons.mp first with rfl | first
              · exact False.elim (not_thirtyThree_singleton shape.1)
              · obtain rfl := List.mem_singleton.mp first
                exact False.elim (not_thirtyThree_singleton shape.1)
          · exact ((p1218_lowerLayer_repairTrace_geometry tail).2.2.1 sa last).trans Finset.sdiff_subset

/-- Reconstruct the actual successive MONO states directly from a literal
focus trace. Every resulting 33B is in the fixed initial lower carrier,
and the exhausted sweep restores no-top on all surviving upper atoms. -/
theorem p1218_mainud_focusTrace_thirtyThreeB_lower
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {origin base : M.proposition1217UD}
    (source : base.state ⊆ origin.state)
    (upper : base.upper ⊆ origin.upper) (lower : base.lower ⊆ origin.lower)
    (noReverse : ∀ a ∈ origin.lower, ∀ b ∈ origin.upper, ¬ M.Parent a b)
    {n : M.Atom}
    (avoid : ∀ a ∈ M.proposition1218MainudFocus base n \ {n},
      a ∉ M.proposition1218MainudX0 origin ∪ M.proposition1218MainudX1 origin)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218MainudFocusTrace hbond base n S steps T)
    (inside : S ⊆ base.state)
    (noBottom : M.NoCBottomFixedEndIn S ((M.proposition1218MainudFocus base n \ {n}) ∩ S))
    (noTop : M.NoCTopFixedEndIn S
      ((base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ S)) :
    T ⊆ S ∧ M.NoCTopFixedEndIn T (base.upper ∩ T) ∧
      ∀ sa ∈ steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ base.lower := by
  induction trace with
  | nil empty =>
      refine ⟨Finset.Subset.refl _, noTop.mono ?_, by simp⟩
      intro a member
      obtain ⟨inUpper, alive⟩ := Finset.mem_inter.mp member
      refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨inUpper, ?_⟩, alive⟩
      intro strict
      have impossible := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp strict).1, alive⟩
      rw [empty] at impossible
      exact Finset.notMem_empty a impossible
  | @cons S mid T p head rest traceInside highest cycle tail ih =>
      let V := base.restrict S traceInside
      have geometry := p1218_mainud_localTrace_geometry cycle
      have midSubset : mid ⊆ S := geometry.1
      have removed : S \ mid ⊆ insert p origin.lower := by
        intro a member
        rcases Finset.mem_insert.mp (geometry.2.2 member) with equal | lowerMember
        · exact Finset.mem_insert.mpr (Or.inl equal)
        · exact Finset.mem_insert_of_mem (lower (Finset.mem_inter.mp lowerMember).1)
      have next := p1218_mainud_highest_lower_cut_mono path acyclic source upper noReverse
        inside midSubset highest removed avoid noBottom noTop
      obtain ⟨lastSubset, lastTop, lastClass⟩ := ih (midSubset.trans inside) next.1 next.2
      refine ⟨lastSubset.trans midSubset, lastTop, ?_⟩
      intro sa member shape
      rcases List.mem_append.mp member with first | last
      · have noTopRegion : V.upper \ ((M.proposition1218MainudFocus base n \ {n}) ∩ S) =
            (base.upper \ (M.proposition1218MainudFocus base n \ {n})) ∩ S := by
          change (base.upper ∩ S) \ _ = _
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have localTop : M.NoCTopFixedEndIn V.state
            (V.upper \ ((M.proposition1218MainudFocus base n \ {n}) ∩ S)) := by
          rw [noTopRegion]
          exact noTop
        have classified := p1218_mainud_localTrace_thirtyThreeB_lower path acyclic regular noTwo
          (inside.trans source) (Finset.inter_subset_left.trans upper)
          (Finset.inter_subset_left.trans lower) noReverse
          (fun a ha => avoid a (Finset.mem_inter.mp ha).1) localTop cycle sa first shape
        exact classified.trans Finset.inter_subset_left
      · exact lastClass sa last shape

end Boltzmann.Molecule.RawIncidence
