module

public import Boltzmann.Molecule.Cutting.Section15ClosureCutLocal

/-!
# A qualified two-sided closure-cleanup order

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
Upper closure atoms are chosen lowest first; after these, lower closure
atoms are chosen highest first. Both choices are proved to be currently
activated on the original carrier. This is an explicitly qualified
two-sided cleanup, not an identification with the printed instruction
"starting from the lowest ones" for the entire mixed closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem twoChildren_mono {h : M.BondOrientationWellFormed}
    {A B : Finset M.Atom} {n : M.Atom} (inside : A ⊆ B)
    (two : M.Section15TwoChildrenIn h A n) : M.Section15TwoChildrenIn h B n := by
  obtain ⟨e, f, distinct, first, second⟩ := two
  exact ⟨e, f, distinct, ⟨first.1, inside first.2⟩, ⟨second.1, inside second.2⟩⟩

private theorem twoParents_mono {h : M.BondOrientationWellFormed}
    {A B : Finset M.Atom} {n : M.Atom} (inside : A ⊆ B)
    (two : M.Section15TwoParentsIn h A n) : M.Section15TwoParentsIn h B n := by
  obtain ⟨e, f, distinct, first, second⟩ := two
  exact ⟨e, f, distinct, ⟨first.1, inside first.2⟩, ⟨second.1, inside second.2⟩⟩

/-- Upper closure membership retains two genuine original child bonds. -/
theorem section15ClosureCut_upper_two (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {n : M.Atom} (member : n ∈ M.section15XPlus h A) :
    M.Section15TwoChildrenIn h (M.section15XPlus h A ∪ A) n := by
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  have stages (q : ℕ) {a : M.Atom} (ha : a ∈ M.section15XPlusStage h A q) :
      M.Section15TwoChildrenIn h (M.section15XPlus h A ∪ A) a := by
    induction q with
    | zero => exact twoChildren_mono Finset.subset_union_right (Finset.mem_filter.mp ha).2.2
    | succ q ih =>
        rcases (Finset.mem_filter.mp ha).2.2 with old | two
        · exact ih old
        · apply twoChildren_mono _ two
          intro b hb
          rcases Finset.mem_union.mp hb with upper | base
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, upper⟩)
          · exact Finset.mem_union_right _ base
  exact stages q stage

/-- Lower closure membership retains two genuine original parent bonds. -/
theorem section15ClosureCut_lower_two (h : M.BondOrientationWellFormed)
    (A : Finset M.Atom) {n : M.Atom} (member : n ∈ M.section15XMinus h A) :
    M.Section15TwoParentsIn h (M.section15XMinus h A ∪ A) n := by
  obtain ⟨q, stage⟩ := (Finset.mem_filter.mp member).2
  have stages (q : ℕ) {a : M.Atom} (ha : a ∈ M.section15XMinusStage h A q) :
      M.Section15TwoParentsIn h (M.section15XMinus h A ∪ A) a := by
    induction q with
    | zero => exact twoParents_mono Finset.subset_union_right (Finset.mem_filter.mp ha).2.2
    | succ q ih =>
        rcases (Finset.mem_filter.mp ha).2.2 with old | two
        · exact ih old
        · apply twoParents_mono _ two
          intro b hb
          rcases Finset.mem_union.mp hb with lower | base
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, lower⟩)
          · exact Finset.mem_union_right _ base
  exact stages q stage

/-- A lowest live upper-closure atom has both original children removed. -/
theorem section15ClosureCut_lowest_upper_active (h : M.BondOrientationWellFormed)
    {A C : Finset M.Atom} (base : A ⊆ C) {n : M.Atom}
    (lowest : M.IsLowestIn (M.section15XPlus h A \ C) n) :
    n ∈ M.section15XZero h C := by
  obtain ⟨inUpper, outside⟩ := Finset.mem_sdiff.mp lowest.1
  obtain ⟨e, f, distinct, first, second⟩ := M.section15ClosureCut_upper_two h A inUpper
  have removed (edge : M.BondEdge) (atAtom : h.parentAtom edge = n)
      (target : h.childAtom edge ∈ M.section15XPlus h A ∪ A) : h.childAtom edge ∈ C := by
    rcases Finset.mem_union.mp target with upper | old
    · by_contra live
      have parent : M.Parent n (h.childAtom edge) := by
        rw [← atAtom]
        exact ⟨edge.val, h.parentVia_endpoints edge⟩
      exact lowest.2 _ (Finset.mem_sdiff.mpr ⟨upper, live⟩) (M.precedes_of_parent parent)
    · exact base old
  exact (M.mem_section15XZero h C n).mpr ⟨outside, e, f, distinct,
    Or.inl ⟨first.1, removed e first.1 first.2⟩,
    Or.inl ⟨second.1, removed f second.1 second.2⟩⟩

/-- A highest live lower-closure atom has both original parents removed. -/
theorem section15ClosureCut_highest_lower_active (h : M.BondOrientationWellFormed)
    {A C : Finset M.Atom} (base : A ⊆ C) {n : M.Atom}
    (highest : M.IsHighestIn (M.section15XMinus h A \ C) n) :
    n ∈ M.section15XZero h C := by
  obtain ⟨inLower, outside⟩ := Finset.mem_sdiff.mp highest.1
  obtain ⟨e, f, distinct, first, second⟩ := M.section15ClosureCut_lower_two h A inLower
  have removed (edge : M.BondEdge) (atAtom : h.childAtom edge = n)
      (target : h.parentAtom edge ∈ M.section15XMinus h A ∪ A) : h.parentAtom edge ∈ C := by
    rcases Finset.mem_union.mp target with lower | old
    · by_contra live
      have parent : M.Parent (h.parentAtom edge) n := by
        rw [← atAtom]
        exact ⟨edge.val, h.parentVia_endpoints edge⟩
      exact highest.2 _ (Finset.mem_sdiff.mpr ⟨lower, live⟩) (M.precedes_of_parent parent)
    · exact base old
  exact (M.mem_section15XZero h C n).mpr ⟨outside, e, f, distinct,
    Or.inr ⟨first.1, removed e first.1 first.2⟩,
    Or.inr ⟨second.1, removed f second.1 second.2⟩⟩

/-- Explicit qualified order: lowest upper first, then highest lower.
No degree, shape, count, or terminal condition is stored in the choice. -/
def Section15ClosureCutChoice (M : RawIncidence) (h : M.BondOrientationWellFormed)
    (A C : Finset M.Atom) (n : M.Atom) : Prop :=
  M.IsLowestIn (M.section15XPlus h A \ C) n ∨
    (M.section15XPlus h A \ C = ∅ ∧ M.IsHighestIn (M.section15XMinus h A \ C) n)

theorem Section15ClosureCutChoice.active {h : M.BondOrientationWellFormed}
    {A C : Finset M.Atom} {n : M.Atom} (choice : M.Section15ClosureCutChoice h A C n)
    (base : A ⊆ C) : n ∈ M.section15XZero h C :=
  choice.elim (M.section15ClosureCut_lowest_upper_active h base)
    (fun lower => M.section15ClosureCut_highest_lower_active h base lower.2)

/-- Every unfinished exact closure carrier has a legal qualified choice. -/
theorem section15ClosureCut_exists_choice (h : M.BondOrientationWellFormed)
    (acyclic : M.ParentAcyclic) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {A C : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (base : A ⊆ C)
    (inside : C ⊆ M.section15X h A ∪ A) (unfinished : C ≠ M.section15X h A ∪ A) :
    ∃ n, M.Section15ClosureCutChoice h A C n := by
  by_cases upper : (M.section15XPlus h A \ C).Nonempty
  · obtain ⟨n, lowest⟩ := M.exists_isLowestIn acyclic upper
    exact ⟨n, Or.inl lowest⟩
  have upperEmpty := Finset.not_nonempty_iff_eq_empty.mp upper
  have lower : (M.section15XMinus h A \ C).Nonempty := by
    by_contra empty
    apply unfinished
    apply Finset.Subset.antisymm inside
    intro n member
    rcases Finset.mem_union.mp member with closure | old
    · by_contra notC
      have outside := M.section15X_not_mem h A closure
      rcases w.mem_plus_or_minus outside with plus | minus
      · have member : n ∈ M.section15XPlus h A := by
          rw [(M.section15X_oriented_eq h top bottom w).1]
          exact Finset.mem_inter.mpr ⟨closure, plus⟩
        exact upper ⟨n, Finset.mem_sdiff.mpr ⟨member, notC⟩⟩
      · have member : n ∈ M.section15XMinus h A := by
          rw [(M.section15X_oriented_eq h top bottom w).2]
          exact Finset.mem_inter.mpr ⟨closure, minus⟩
        exact empty ⟨n, Finset.mem_sdiff.mpr ⟨member, notC⟩⟩
    · exact base old
  obtain ⟨n, highest⟩ := M.exists_isHighestIn acyclic lower
  exact ⟨n, Or.inr ⟨upperEmpty, highest⟩⟩

end
end Boltzmann.Molecule.RawIncidence
