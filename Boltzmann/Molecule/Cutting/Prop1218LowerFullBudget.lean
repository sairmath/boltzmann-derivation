module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullCost

/-!
# Original full-component budget through actual lower deletions

Every actual surviving full component is exactly an original full
component, not merely contained in one. Thus the full-component carriers
form a subset under arbitrary actual deletions. Deleting an atom from an
original full component removes that entry, paying one actual Four cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual surviving full components are unchanged original atom sets.
No component identity or full-count bound is assumed. -/
theorem p1218_fullComponents_subset_of_state_subset
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S T : Finset M.Atom} (subset : T ⊆ S) :
    M.p1218_fullLowerComponents T T ⊆ M.p1218_fullLowerComponents S S := by
  classical
  intro C member
  obtain ⟨component, full⟩ := Finset.mem_filter.mp member
  obtain ⟨a, alive, current⟩ := (p1218_mem_lowerComponents T T C).mp component
  have inside : C ⊆ T := by
    rw [← current]
    exact p1218_lowerComponent_subset T T a
  have currentPost := p1218_lowerComponent_eq_postCutComponent (S := T) alive
  have postFull : M.r106IsFullIn T (M.postCutComponentOfAtomIn T T ⟨a, alive⟩) := by
    rw [← currentPost, current]
    exact full
  have currentRaw : M.componentOfAtomIn T ⟨a, alive⟩ = C := by
    rw [← p1218_postCutComponent_eq_of_postCutFull path top bottom postFull,
      ← currentPost, current]
  have rawFull : M.r106IsFullIn T (M.componentOfAtomIn T ⟨a, alive⟩) := by
    rw [currentRaw]
    exact full
  have keep : T = S ∩ T := (Finset.inter_eq_right.mpr subset).symm
  have originalRaw : M.componentOfAtomIn S ⟨a, subset alive⟩ = C :=
    (p1218_full_layer_component_eq path top bottom keep rawFull).trans currentRaw
  have oldInside : M.proposition1218StageTwoLowerComponent S S a ⊆ C := by
    rw [p1218_lowerComponent_eq_postCutComponent (subset alive), ← originalRaw]
    exact M.postCutComponentOfAtomIn_subset_componentOfAtomIn S S ⟨a, subset alive⟩
  have currentInside : C ⊆ M.proposition1218StageTwoLowerComponent S S a := by
    rw [← current]
    exact p1218_lowerComponent_mono subset subset a
  have original : M.proposition1218StageTwoLowerComponent S S a = C :=
    Finset.Subset.antisymm oldInside currentInside
  apply Finset.mem_filter.mpr
  refine ⟨(p1218_mem_lowerComponents S S C).mpr ⟨a, subset alive, original⟩, ?_⟩
  exact M.r106_isFullIn_of_isFullIn_of_subset path regular top bottom subset inside full

/-- If a deleted atom belonged to a full original component, that exact
entry disappears from the actual remaining full-component budget. -/
theorem p1218_fullComponents_drop_of_removed_full_atom
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S T : Finset M.Atom} (subset : T ⊆ S) {n : M.Atom}
    (member : n ∈ S) (removed : n ∉ T)
    (full : M.r106IsFullIn S (M.proposition1218StageTwoLowerComponent S S n)) :
    (M.p1218_fullLowerComponents T T).card + 1 ≤
      (M.p1218_fullLowerComponents S S).card := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S S n
  have original : C ∈ M.p1218_fullLowerComponents S S :=
    Finset.mem_filter.mpr ⟨(p1218_mem_lowerComponents S S C).mpr ⟨n, member, rfl⟩, full⟩
  have absent : C ∉ M.p1218_fullLowerComponents T T := by
    intro survives
    obtain ⟨a, _, same⟩ := (p1218_mem_lowerComponents T T C).mp (Finset.mem_filter.mp survives).1
    have inside : C ⊆ T := by
      rw [← same]
      exact p1218_lowerComponent_subset T T a
    exact removed (inside (p1218_lowerComponent_self member))
  have kept : M.p1218_fullLowerComponents T T ⊆ (M.p1218_fullLowerComponents S S).erase C := by
    intro D present
    exact Finset.mem_erase.mpr ⟨fun equal => absent (equal ▸ present),
      p1218_fullComponents_subset_of_state_subset path regular top bottom subset present⟩
  have bound := Finset.card_le_card kept
  have erased := Finset.card_erase_add_one original
  omega

end Boltzmann.Molecule.RawIncidence
