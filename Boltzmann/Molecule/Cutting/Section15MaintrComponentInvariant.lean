module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentSpec
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedState

/-!
# Section 15: componentwise SELECT2 preserves actual-state properness

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2).
Each SELECT2 is evaluated on its own actual current component. Disjoint
components have no original joining bond, so subsequent cuts preserve
the whole-current-state degrees on previously processed components.
The induction below does not identify independently chosen SELECT2 runs.
Its initial no-bottom, degree and forest conditions are structural; its
final properness and degree conditions are derived, not assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The literal original carrier of a list of component sets. -/
def section15MaintrComponentCarrier {M : RawIncidence}
    (components : List (Finset M.Atom)) : Finset M.Atom :=
  components.toFinset.biUnion id

@[simp] theorem section15MaintrComponentCarrier_nil (M : RawIncidence) :
    section15MaintrComponentCarrier ([] : List (Finset M.Atom)) = ∅ := by
  simp [section15MaintrComponentCarrier]

@[simp] theorem section15MaintrComponentCarrier_cons {M : RawIncidence}
    (C : Finset M.Atom) (rest : List (Finset M.Atom)) :
    section15MaintrComponentCarrier (C :: rest) = C ∪ section15MaintrComponentCarrier rest := by
  simp [section15MaintrComponentCarrier]

@[simp] theorem mem_section15MaintrComponentCarrier {M : RawIncidence}
    (components : List (Finset M.Atom)) (n : M.Atom) :
    n ∈ section15MaintrComponentCarrier components ↔ ∃ C ∈ components, n ∈ C := by
  simp [section15MaintrComponentCarrier]

/-- Separation retains both distinct atoms and absence of original bonds. -/
def Section15MaintrComponentSeparated (M : RawIncidence) (C D : Finset M.Atom) : Prop :=
  Disjoint C D ∧ ∀ a ∈ C, ∀ b ∈ D, ¬ M.BondAdjacent a b

private theorem proper_union {M : RawIncidence} {S C D : Finset M.Atom}
    (left : M.ToyProper S C) (right : M.ToyProper S D)
    (separate : ∀ a ∈ C, ∀ b ∈ D, ¬ M.BondAdjacent a b) : M.ToyProper S (C ∪ D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n member
    rcases Finset.mem_union.mp member with member | member
    · exact left.1 n member
    · exact right.1 n member
  · intro n hn m hm edge shape
    rcases Finset.mem_union.mp hn with hn | hn <;>
      rcases Finset.mem_union.mp hm with hm | hm
    · exact left.2.1 n hn m hm edge shape
    · exact separate n hn m hm edge
    · exact separate m hm n hn (M.bondAdjacent_symm edge)
    · exact right.2.1 n hn m hm edge shape
  · intro n hn m hm r hr distinct edge₁ edge₂ shape
    rcases Finset.mem_union.mp hm with hm | hm
    · have first : n ∈ C := by
        rcases Finset.mem_union.mp hn with hn | hn
        · exact hn
        · exact False.elim (separate m hm n hn (M.bondAdjacent_symm edge₁))
      have last : r ∈ C := by
        rcases Finset.mem_union.mp hr with hr | hr
        · exact hr
        · exact False.elim (separate m hm r hr (M.bondAdjacent_symm edge₂))
      exact left.2.2 n first m hm r last distinct edge₁ edge₂ shape
    · have first : n ∈ D := by
        rcases Finset.mem_union.mp hn with hn | hn
        · exact False.elim (separate n hn m hm edge₁)
        · exact hn
      have last : r ∈ D := by
        rcases Finset.mem_union.mp hr with hr | hr
        · exact False.elim (separate r hr m hm edge₂)
        · exact hr
      exact right.2.2 n first m hm r last distinct edge₁ edge₂ shape

private theorem head_separated_carrier {M : RawIncidence}
    {C : Finset M.Atom} {rest : List (Finset M.Atom)}
    (separated : (C :: rest).Pairwise M.Section15MaintrComponentSeparated) :
    M.Section15MaintrComponentSeparated C (section15MaintrComponentCarrier rest) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro n first second
    obtain ⟨D, member, inD⟩ := (mem_section15MaintrComponentCarrier rest n).mp second
    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp separated).1 D member).1 first inD
  · intro a first b second edge
    obtain ⟨D, member, inD⟩ := (mem_section15MaintrComponentCarrier rest b).mp second
    exact ((List.pairwise_cons.mp separated).1 D member).2 a first b inD edge

private theorem component_piece_noBottom (M : RawIncidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    {S C : Finset M.Atom} (noBottom : M.NoCBottomFixedEndIn S C) :
    ∀ p : M.Port, M.portAtom p ∈ C → M.portSide p = .bottom →
      M.piecePortForm S C p ≠ .nonemptyEnd .fixed := by
  intro p member side
  have nonfixed : p ∈ M.nonFixedPiecePortsIn S C (M.portAtom p) := by
    rw [M.nonFixedPiecePortsIn_eq path (M.isRegular_of_isCMolecule allC) member]
    exact (M.mem_nonFixedPortsIn _ _ _).mpr ⟨rfl, noBottom p member (allC _) side⟩
  exact ((M.mem_nonFixedPiecePortsIn _ _ _ _).mp nonfixed).2

/-- Properness and degree three/four for the genuine componentwise final
state. All degrees use its whole surviving carrier, not the base alone. -/
theorem Section15MaintrComponentRun.proper_degrees
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    (acyclic : M.ParentAcyclic) (orientation : M.BondOrientationWellFormed)
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining)
    (noBottom : M.NoCBottomFixedEndIn state.remaining (section15MaintrComponentCarrier components))
    (noTwoDegree : ∀ n ∈ section15MaintrComponentCarrier components,
      M.degreeIn state.remaining n ≠ 2)
    (forest : (M.inducedBondMultigraph orientation
      (section15MaintrComponentCarrier components \ marks)).IsForest) :
    M.ToyProper fin.remaining (section15MaintrComponentCarrier components ∩ fin.remaining) ∧
      ∀ n ∈ section15MaintrComponentCarrier components ∩ fin.remaining,
        M.degreeIn fin.remaining n = 3 ∨ M.degreeIn fin.remaining n = 4 := by
  induction run with
  | nil => simp [ToyProper]
  | @cons state C rest entries outputs residuals fin tail ih =>
    let entry := state.selection C marks
    let selected := entry.selected path allC
    let D := section15MaintrComponentCarrier rest
    have forest' : (M.inducedBondMultigraph orientation ((C ∪ D) \ marks)).IsForest := by
      rw [section15MaintrComponentCarrier_cons] at forest
      exact forest
    have split := head_separated_carrier separated
    have Cinside : C ⊆ state.remaining := fun n hn => inside (by simp [hn])
    have Dinside : D ⊆ state.remaining := fun n hn => inside (by simp [D, hn])
    have intact : entry.component = C := Finset.inter_eq_right.mpr Cinside
    have selectedC : selected ⊆ C := by
      simpa only [← intact] using entry.selected_subset path allC
    have noBottomC : M.NoCBottomFixedEndIn state.remaining entry.component := by
      rw [intact]
      exact noBottom.mono (by intro n hn; simp [hn])
    have noDegreeC : ∀ n ∈ entry.component,
        M.pieceDegree state.remaining entry.component n ≠ 2 := by
      intro n member
      rw [M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) member]
      exact noTwoDegree n (by simp [← intact, member])
    have forestC : (M.inducedBondMultigraph orientation
        (entry.component \ (marks ∩ entry.component))).IsForest := by
      apply M.section15_induced_forest_subset orientation (T := (C ∪ D) \ marks) ?_ forest'
      intro n member
      obtain ⟨first, second⟩ := Finset.mem_sdiff.mp member
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (intact ▸ first), ?_⟩
      exact fun marked => second (Finset.mem_inter.mpr ⟨marked, first⟩)
    have localResult := M.section15MaintrSelectedState_output entry.before entry.stateMap
      path allC entry.wellFormed entry.component Finset.inter_subset_left orientation
      state.noTwo (marks ∩ entry.component)
      (component_piece_noBottom M path allC noBottomC) noDegreeC forestC
    have localProper : M.ToyProper (state.remaining \ selected) (C \ selected) := by
      have result : M.ToyProper (state.remaining \ selected) (entry.component \ selected) := localResult.1
      rwa [intact] at result
    have localDegrees : ∀ n ∈ C \ selected,
        M.degreeIn (state.remaining \ selected) n = 3 ∨
          M.degreeIn (state.remaining \ selected) n = 4 := by
      have result : ∀ n ∈ entry.component \ selected,
          M.degreeIn (state.remaining \ selected) n = 3 ∨
            M.degreeIn (state.remaining \ selected) n = 4 := localResult.2.1
      rwa [intact] at result
    have Dnot : ∀ n ∈ D, n ∉ selected := by
      intro n member selectedMem
      exact Finset.disjoint_left.mp split.1 (selectedC selectedMem) member
    have Dnext : D ⊆ (state.advance path allC C marks).remaining :=
      fun n member => Finset.mem_sdiff.mpr ⟨Dinside member, Dnot n member⟩
    have Dsame : D \ selected = D := by
      ext n
      simp only [Finset.mem_sdiff]
      exact ⟨And.left, fun member => ⟨member, Dnot n member⟩⟩
    have degreeD : ∀ n ∈ D,
        M.degreeIn (state.advance path allC C marks).remaining n = M.degreeIn state.remaining n := by
      intro n member
      exact M.toy_degree_cut_of_not_adjacent path allC (Dnext member)
        (fun a selectedMem => split.2 a (selectedC selectedMem) n member)
    have nextBottom : M.NoCBottomFixedEndIn
        (state.advance path allC C marks).remaining D := by
      have result := M.section15Trans_noBottom_cut_set path acyclic allC Dinside
        (noBottom.mono (by intro n hn; simp [D, hn]))
        (C := selected) (fun a selectedMem q member edge =>
          split.2 a (selectedC selectedMem) q (Finset.mem_sdiff.mp member).1 (Or.inr edge))
      rwa [Dsame] at result
    have nextForest : (M.inducedBondMultigraph orientation (D \ marks)).IsForest :=
      M.section15_induced_forest_subset orientation (T := (C ∪ D) \ marks)
        (fun n member => Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp member).1,
            (Finset.mem_sdiff.mp member).2⟩) forest'
    have tailResult := ih (List.pairwise_cons.mp separated).2 Dnext nextBottom
      (fun n member => by rw [degreeD n member]; exact noTwoDegree n (by simp [member])) nextForest
    have laterSubset : section15MaintrComponentSelectedUnion path allC entries ⊆ D :=
      tail.selectedUnion_subset (fun E member n hn =>
        (mem_section15MaintrComponentCarrier rest n).mpr ⟨E, member, hn⟩)
    have firstSurvives : C \ selected ⊆ fin.remaining := by
      intro n member
      rw [tail.remaining_eq_sdiff]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Cinside (Finset.mem_sdiff.mp member).1, (Finset.mem_sdiff.mp member).2⟩, ?_⟩
      exact fun later => Finset.disjoint_left.mp split.1
        (Finset.mem_sdiff.mp member).1 (laterSubset later)
    have firstDegree : ∀ n ∈ C \ selected,
        M.degreeIn fin.remaining n = M.degreeIn (state.remaining \ selected) n := by
      intro n member
      rw [tail.remaining_eq_sdiff]
      apply M.toy_degree_cut_of_not_adjacent path allC
        (by simpa only [tail.remaining_eq_sdiff] using firstSurvives member)
      intro a later edge
      exact split.2 n (Finset.mem_sdiff.mp member).1 a (laterSubset later)
        (M.bondAdjacent_symm edge)
    have finalCarrier : (C ∪ D) ∩ fin.remaining = (C \ selected) ∪ (D ∩ fin.remaining) := by
      ext n
      constructor
      · intro member
        obtain ⟨left, finalMem⟩ := Finset.mem_inter.mp member
        rcases Finset.mem_union.mp left with inC | inD
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨inC, (Finset.mem_sdiff.mp (tail.remaining_subset finalMem)).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨inD, finalMem⟩)
      · intro member
        rcases Finset.mem_union.mp member with first | later
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp first).1, firstSurvives first⟩
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_inter.mp later).1, (Finset.mem_inter.mp later).2⟩
    rw [section15MaintrComponentCarrier_cons, finalCarrier]
    constructor
    · exact proper_union (localProper.of_degree_eq firstDegree) tailResult.1
        (fun a member b other => split.2 a (Finset.mem_sdiff.mp member).1
          b (Finset.mem_inter.mp other).1)
    · intro n member
      rcases Finset.mem_union.mp member with first | later
      · rw [firstDegree n first]
        exact localDegrees n first
      · exact tailResult.2 n later

end
end Boltzmann.Molecule.RawIncidence
