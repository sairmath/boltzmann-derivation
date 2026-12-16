module

public import Boltzmann.Molecule.Section15CausalPhysicalWordBranch
public import Boltzmann.Molecule.PhysicalOpenGapWordChoice
public import Boltzmann.Molecule.PhysicalOpenGapPriorityBranches
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Countable measurable causal-word source partition and output choice

Source: Appendix A's measurable finite-history branch argument. Enumerate
the existing original finite ordered-pair words, retaining repetitions
and orientations, and disjoint their GENUINE causal physical sources.
Both clocks and all physical coordinates vary jointly. Every selected
value is the value of an actually admitted original word.

This is not a flow existence or uniqueness assertion. In particular the
countable word enumeration is not a global molecule/root-fiber enumeration
or a replacement for equation (3.20). Physical flow coverage and rigidity
are proved separately before applying this measurable choice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
noncomputable section
open Classical Boltzmann.Molecule MeasureTheory Set

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (labels : NormalizedLineLabeling M)

/-- The causal restriction preserves the jointly measurable ORIGINAL map. -/
theorem measurable_section15CausalPhysicalWordBranch_joint
    (word past : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    Measurable (fun state : (ℝ × ℝ) × Configuration d M.lineCount =>
      section15CausalPhysicalWordBranch he reading Lambda Gamma
        labels state.1.1 state.1.2 word past state.2) :=
  measurable_definition73PhysicalOpenGapCollisionWordBranch_joint he labels word

/-- Countable priority cells in the SAME two-clock physical carrier. -/
def section15CausalAEWordPrioritySource (index : ℕ) :
    Set ((ℝ × ℝ) × Configuration d M.lineCount) :=
  disjointed (fun n => {state | state.2 ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
    labels state.1.1 state.1.2 (definition73CollisionWordNatEnumeration M n) []).source}) index

theorem section15CausalAEWordPrioritySource_subset (index : ℕ) :
    section15CausalAEWordPrioritySource (d := d) he reading Lambda Gamma labels index ⊆
      {state | state.2 ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
        labels state.1.1 state.1.2 (definition73CollisionWordNatEnumeration M index) []).source} :=
  disjointed_subset _ index

theorem measurableSet_section15CausalAEWordPrioritySource (index : ℕ) :
    MeasurableSet (section15CausalAEWordPrioritySource (d := d) he reading Lambda Gamma labels index) :=
  MeasurableSet.disjointed (fun n => measurableSet_section15CausalPhysicalWordBranch_source_joint
    he reading Lambda Gamma labels (definition73CollisionWordNatEnumeration M n) []) index

/-- Only priority cells, not original collision-word sources, are disjoint. -/
theorem section15CausalAEWordPrioritySource_pairwise :
    Pairwise (fun i j => Disjoint
      (section15CausalAEWordPrioritySource (d := d) he reading Lambda Gamma labels i)
      (section15CausalAEWordPrioritySource he reading Lambda Gamma labels j)) :=
  disjoint_disjointed _

/-- Exact source-union equality retains every genuinely admitted word. -/
theorem section15CausalAEWordPrioritySource_iUnion :
    (⋃ index : ℕ, section15CausalAEWordPrioritySource (d := d) he reading Lambda Gamma labels index) =
      {state | ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        state.2 ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
          labels state.1.1 state.1.2 word []).source} := by
  simp only [section15CausalAEWordPrioritySource, iUnion_disjointed]
  ext state
  constructor
  · intro member
    obtain ⟨index, source⟩ := Set.mem_iUnion.mp member
    exact ⟨definition73CollisionWordNatEnumeration M index, source⟩
  · rintro ⟨word, source⟩
    obtain ⟨index, rfl⟩ := definition73CollisionWordNatEnumeration_surjective M word
    exact Set.mem_iUnion.mpr ⟨index, source⟩

/-- A joint measurable output choice from these exact countable cells.
Covered values come from an admitted word; uncovered values are uncertified. -/
theorem exists_measurable_section15CausalAEWordChoice :
    ∃ choice : (ℝ × ℝ) × Configuration d M.lineCount → Configuration d M.lineCount,
      Measurable choice ∧
        ∀ state : (ℝ × ℝ) × Configuration d M.lineCount,
          (∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            state.2 ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
              labels state.1.1 state.1.2 word []).source) →
          ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
            state.2 ∈ (section15CausalPhysicalWordBranch he reading Lambda Gamma
              labels state.1.1 state.1.2 word []).source ∧
            choice state = section15CausalPhysicalWordBranch he reading Lambda Gamma
              labels state.1.1 state.1.2 word [] state.2 := by
  let cells := section15CausalAEWordPrioritySource (d := d) he reading Lambda Gamma labels
  let values (index : ℕ) (state : (ℝ × ℝ) × Configuration d M.lineCount) :=
    section15CausalPhysicalWordBranch he reading Lambda Gamma labels state.1.1 state.1.2
      (definition73CollisionWordNatEnumeration M index) [] state.2
  obtain ⟨choice, measurableChoice, agrees⟩ := exists_measurable_piecewise cells
    (measurableSet_section15CausalAEWordPrioritySource he reading Lambda Gamma labels) values
    (fun n => measurable_section15CausalPhysicalWordBranch_joint he reading Lambda Gamma labels
      (definition73CollisionWordNatEnumeration M n) []) (by
        intro first second different state member
        exact (Set.disjoint_left.mp
          (section15CausalAEWordPrioritySource_pairwise he reading Lambda Gamma labels different)
          member.1 member.2).elim)
  refine ⟨choice, measurableChoice, ?_⟩
  intro state covered
  have inUnion : state ∈ ⋃ index, cells index := by
    rw [section15CausalAEWordPrioritySource_iUnion]
    exact covered
  obtain ⟨index, member⟩ := Set.mem_iUnion.mp inUnion
  exact ⟨definition73CollisionWordNatEnumeration M index,
    section15CausalAEWordPrioritySource_subset he reading Lambda Gamma labels index member,
    agrees index member⟩

end
end Boltzmann.HardSphere.Section15
