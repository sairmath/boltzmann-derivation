module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFourAnchorX1

/-!
# The full original upper-component alternative for MAINUD anchors

If the original preferred candidate set is empty after actual cleanup,
every current upper atom has degree four. Its current component is then
full in the whole current state, so the exact full-component preservation
law identifies it with its original upper component and transports fullness
back to the original whole state. No component budget is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Restricting both parts of an actual UD partition forces the surviving
upper carrier to be exactly original upper intersected with the current
whole state. An omitted surviving upper atom could belong to neither part. -/
theorem p1218_mainud_upper_eq_original_inter
    {origin current : M.proposition1217UD}
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower) :
    current.upper = origin.upper ∩ current.state := by
  apply Finset.Subset.antisymm
  · exact fun _ member => Finset.mem_inter.mpr
      ⟨upper member, proposition1217_upper_subset_state current member⟩
  · intro a member
    obtain ⟨original, alive⟩ := Finset.mem_inter.mp member
    have parts : a ∈ current.upper ∪ current.lower := current.union_eq.symm ▸ alive
    exact (Finset.mem_union.mp parts).resolve_right
      (fun below => Finset.disjoint_left.mp origin.disjoint_parts original (lower below))

/-- The empty-candidate branch chooses from a component which is literally
an original full upper component. This is the other original component
charge in Proposition 13.13; degrees remain measured in the whole state. -/
theorem p1218_mainud_empty_candidates_original_full_component
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {origin current : M.proposition1217UD}
    (source : current.state ⊆ origin.state)
    (upper : current.upper ⊆ origin.upper) (lower : current.lower ⊆ origin.lower)
    (degrees : ∀ a ∈ current.upper, M.degreeIn current.state a = 3 ∨ M.degreeIn current.state a = 4)
    (empty : M.proposition1218MainudCandidates origin current = ∅)
    {n : M.Atom} (anchor : n ∈ current.upper) :
    M.componentOfAtomIn origin.upper ⟨n, upper anchor⟩ =
      M.componentOfAtomIn current.upper ⟨n, anchor⟩ ∧
    M.r106IsFullIn origin.state (M.componentOfAtomIn origin.upper ⟨n, upper anchor⟩) := by
  classical
  have full : M.r106IsFullIn current.state (M.componentOfAtomIn current.upper ⟨n, anchor⟩) := by
    intro a member
    have alive := M.componentOfAtomIn_subset current.upper ⟨n, anchor⟩ member
    apply (degrees a alive).resolve_left
    intro three
    have impossible : a ∈ M.proposition1218MainudCandidates origin current :=
      Finset.mem_filter.mpr ⟨alive, Or.inr three⟩
    rw [empty] at impossible
    exact Finset.notMem_empty a impossible
  have canonical := p1218_mainud_upper_eq_original_inter upper lower
  have identity := p1218_full_layer_component_eq path top bottom canonical full
  refine ⟨identity, ?_⟩
  rw [identity]
  exact M.r106_isFullIn_of_isFullIn_of_subset path regular top bottom source
    ((M.componentOfAtomIn_subset current.upper ⟨n, anchor⟩).trans
      (proposition1217_upper_subset_state current)) full

end Boltzmann.Molecule.RawIncidence
