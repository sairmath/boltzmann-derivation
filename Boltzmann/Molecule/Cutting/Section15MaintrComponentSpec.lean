module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentExecution
public import Mathlib.Data.Finset.Pairwise

/-!
# Section 15: exact componentwise execution carrier and intact components

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2), page 184.
The actual initial component list is pairwise disjoint. Earlier selected
cuts therefore remove no atom of a component not yet processed. Each
recorded SELECT2 input is the full original component, not a shrunken or
replacement set. The final carrier is the original current state minus
the literal union of the recorded choices. All physical states and maps
remain those of the constructed execution, and no global-choice equality
or output-count premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The complete original component list has pairwise disjoint entries. -/
theorem section15MaintrComponents_pairwise (M : RawIncidence) (base : Finset M.Atom) :
    (M.section15MaintrComponents base).Pairwise Disjoint := by
  apply List.pairwise_of_coe_toFinset_pairwise
  · simpa only [section15MaintrComponents, Finset.toList_toFinset] using
      M.section15Select2Initial_pairwise_disjoint base
  · exact M.section15MaintrComponents_nodup base

/-- Literal union of the selected original atom sets in the recorded run. -/
def section15MaintrComponentSelectedUnion {M : RawIncidence}
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (entries : List M.Section15MaintrComponentSelection) : Finset M.Atom :=
  entries.foldr (fun entry selected => entry.selected path allC ∪ selected) ∅

@[simp] theorem mem_section15MaintrComponentSelectedUnion {M : RawIncidence}
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (entries : List M.Section15MaintrComponentSelection) (n : M.Atom) :
    n ∈ section15MaintrComponentSelectedUnion path allC entries ↔
      ∃ entry ∈ entries, n ∈ entry.selected path allC := by
  induction entries with
  | nil => simp [section15MaintrComponentSelectedUnion]
  | cons entry rest ih =>
    change n ∈ entry.selected path allC ∪ section15MaintrComponentSelectedUnion path allC rest ↔ _
    rw [Finset.mem_union, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (first | ⟨other, member, later⟩)
      · exact ⟨entry, Or.inl rfl, first⟩
      · exact ⟨other, Or.inr member, later⟩
    · rintro ⟨other, equal | member, selected⟩
      · exact Or.inl (equal ▸ selected)
      · exact Or.inr ⟨other, member, selected⟩

private theorem component_fold_eq_sdiff {M : RawIncidence}
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (entries : List M.Section15MaintrComponentSelection) (S : Finset M.Atom) :
    entries.foldl (fun T entry => T \ entry.selected path allC) S =
      S \ section15MaintrComponentSelectedUnion path allC entries := by
  induction entries generalizing S with
  | nil => simp [section15MaintrComponentSelectedUnion]
  | cons entry rest ih =>
    rw [List.foldl_cons, ih]
    ext n
    simp only [section15MaintrComponentSelectedUnion, List.foldr_cons,
      Finset.mem_sdiff, Finset.mem_union]
    tauto

namespace Section15MaintrComponentRun
variable {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
  {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
  {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
  {outputs residuals : List MoleculeData}

/-- No previous selected free cut removes any atom of the component
currently being processed. Thus the intersection in the generic executor
is exactly the source's whole original connected component. -/
theorem components_intact (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin)
    (disjoint : components.Pairwise Disjoint)
    (inside : ∀ C ∈ components, C ⊆ state.remaining) :
    ∀ entry ∈ entries, entry.component = entry.requested := by
  induction run with
  | nil => simp
  | @cons state C rest entries outputs residuals fin tail ih =>
    have inState : C ⊆ state.remaining := inside C List.mem_cons_self
    have laterInside : ∀ D ∈ rest, D ⊆ (state.advance path allC C marks).remaining := by
      intro D member n inD
      refine Finset.mem_sdiff.mpr ⟨inside D (List.mem_cons_of_mem C member) inD, ?_⟩
      intro selected
      have inC := (Finset.mem_inter.mp
        ((state.selection C marks).selected_subset path allC selected)).2
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp disjoint).1 D member) inC inD
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact Finset.inter_eq_right.mpr inState
    · exact ih (List.pairwise_cons.mp disjoint).2 laterInside entry member

/-- Every recorded current physical carrier retains no-two; the proof
comes from actual fixed-branch preservation at every preceding step. -/
theorem entries_noTwo (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) :
    ∀ entry ∈ entries, entry.carrier.incidence.NoTwoOvSegments := by
  induction run with
  | nil => simp
  | cons state C tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact state.noTwo
    · exact ih entry member

/-- The original supplied marks are recorded unchanged; each local SELECT2
itself intersects them with the actual component. -/
theorem entries_marks (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) : ∀ entry ∈ entries, entry.marks = marks := by
  induction run with
  | nil => simp
  | cons state C tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · rfl
    · exact ih entry member

/-- Exact final original carrier, with the actual recorded selected union. -/
theorem remaining_eq_sdiff (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) :
    fin.remaining = state.remaining \ section15MaintrComponentSelectedUnion path allC entries :=
  run.remaining.trans (component_fold_eq_sdiff path allC entries state.remaining)

/-- Every selected atom belongs to one of the requested components. -/
theorem selectedUnion_subset (run : M.Section15MaintrComponentRun path allC marks state components
    entries outputs residuals fin) {base : Finset M.Atom}
    (inside : ∀ C ∈ components, C ⊆ base) :
    section15MaintrComponentSelectedUnion path allC entries ⊆ base := by
  induction run with
  | nil => simp [section15MaintrComponentSelectedUnion]
  | cons state C tail ih =>
    intro n member
    rcases Finset.mem_union.mp member with first | later
    · exact inside C List.mem_cons_self
        (Finset.mem_inter.mp ((state.selection C marks).selected_subset path allC first)).2
    · exact ih (fun D member => inside D (List.mem_cons_of_mem C member)) later

end Section15MaintrComponentRun

/-- On the actual complete component list, every recorded SELECT2 input
is a full nonempty connected component of the original live base. -/
theorem section15MaintrComponentExecute_components (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (base : Finset M.Atom) (inside : base ⊆ state.remaining) :
    let result := M.section15MaintrComponentExecute path allC marks state (M.section15MaintrComponents base)
    ∀ entry ∈ result.entries,
      entry.component = entry.requested ∧
      entry.requested ∈ M.section15MaintrComponents base ∧
      M.Section15Select2Connected entry.component := by
  dsimp only
  have run := M.section15MaintrComponentExecute_run path allC marks state (M.section15MaintrComponents base)
  have intact := run.components_intact (M.section15MaintrComponents_pairwise base)
    (fun C member => (M.section15MaintrComponent_subset member).trans inside)
  intro entry member
  have componentMem : entry.requested ∈ M.section15MaintrComponents base := by
    rw [← run.requested]
    exact List.mem_map.mpr ⟨entry, member, rfl⟩
  refine ⟨intact entry member, componentMem, ?_⟩
  rw [intact entry member]
  exact M.section15MaintrComponent_connected componentMem

/-- Every supplied marked atom still in the live base is selected in its
own actual component. No identification of the supplied marks with Y1 is assumed. -/
theorem section15MaintrComponentExecute_marks (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (marks : Finset M.Atom) (state : M.Section15MaintrComponentState)
    (base : Finset M.Atom) (inside : base ⊆ state.remaining) :
    let result := M.section15MaintrComponentExecute path allC marks state (M.section15MaintrComponents base)
    marks ∩ base ⊆ section15MaintrComponentSelectedUnion path allC result.entries := by
  dsimp only
  have run := M.section15MaintrComponentExecute_run path allC marks state (M.section15MaintrComponents base)
  have intact := M.section15MaintrComponentExecute_components path allC marks state base inside
  intro n member
  obtain ⟨marked, inBase⟩ := Finset.mem_inter.mp member
  rw [← M.section15MaintrComponents_cover base] at inBase
  obtain ⟨C, componentMem, inC⟩ := Finset.mem_biUnion.mp inBase
  have listed := List.mem_toFinset.mp componentMem
  rw [← run.requested] at listed
  obtain ⟨entry, entryMem, same⟩ := List.mem_map.mp listed
  apply (mem_section15MaintrComponentSelectedUnion path allC _ n).mpr
  refine ⟨entry, entryMem, entry.marks_seed path allC ?_⟩
  rw [run.entries_marks entry entryMem, (intact entry entryMem).1, same]
  exact Finset.mem_inter.mpr ⟨marked, inC⟩

end
end Boltzmann.Molecule.RawIncidence
