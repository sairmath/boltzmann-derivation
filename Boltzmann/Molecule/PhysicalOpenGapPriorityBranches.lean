module

public import Boltzmann.Molecule.PhysicalOpenGapWordMeasurableRestriction
public import Mathlib.Data.Countable.Defs
public import Mathlib.Order.Disjointed

/-!
# Exact measurable priority restrictions of physical collision-word branches

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the source partition used in (A.1)--(A.2). Enumerate ALL
original ordered-pair words by a proved surjective natural-number map.
Repetitions and opposite pair orientations are retained.

Intersect a supplied measurable good domain with the disjointed sequence
of original physical word sources. Restrict the SAME partial equivalences
to these exact priority pieces. Their sources are pairwise disjoint and
cover the good domain whenever genuine word coverage holds there; both
restricted maps preserve the corresponding source/target volumes.

The original sources are not asserted disjoint, and no flow, coverage,
support identity, or integral law is hypothesized by the definitions.
The later actual E-consumer must supply its proved good domain and genuine
coverage/output identifications.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped Function

noncomputable section

/-- A surjective enumeration of the ORIGINAL finite ordered-pair words.
Repeated codes are harmless; no quotient or pair orientation is removed. -/
def definition73CollisionWordNatEnumeration (M : RawIncidence) :
    ℕ → List {pair : M.Line × M.Line // pair.1 ≠ pair.2} :=
  Classical.choose (exists_surjective_nat
    (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}))

/-- Every original word occurs in the same enumeration. -/
theorem definition73CollisionWordNatEnumeration_surjective (M : RawIncidence) :
    Function.Surjective (definition73CollisionWordNatEnumeration M) :=
  Classical.choose_spec (exists_surjective_nat
    (List {pair : M.Line × M.Line // pair.1 ≠ pair.2}))

/-- The same physical partial equivalence, restricted to the measurable
good domain and its exact source-priority piece. -/
def definition73PhysicalOpenGapPriorityBranch
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (index : ℕ) :
    PartialEquiv (Configuration d M.lineCount) (Configuration d M.lineCount) :=
  definition73PhysicalOpenGapCollisionWordRestrict he labels initialClock queryClock
    (definition73CollisionWordNatEnumeration M index)
    (good ∩ disjointed (fun n => (definition73PhysicalOpenGapCollisionWordBranch
      he labels initialClock queryClock (definition73CollisionWordNatEnumeration M n)).source) index)

/-- Exact source equality; the original branch-source test is redundant
because the priority piece is already contained in that original source. -/
theorem definition73PhysicalOpenGapPriorityBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (index : ℕ) :
    (definition73PhysicalOpenGapPriorityBranch he labels initialClock queryClock good index).source =
      good ∩ disjointed (fun n => (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock (definition73CollisionWordNatEnumeration M n)).source) index := by
  rw [definition73PhysicalOpenGapPriorityBranch,
    definition73PhysicalOpenGapCollisionWordRestrict_source]
  apply Set.inter_eq_right.mpr
  intro initial member
  exact disjointed_subset _ index member.2

/-- Both maps and their exact priority source/target are measurable. -/
theorem definition73PhysicalOpenGapPriorityBranch_measurableData
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) :
    let branch := definition73PhysicalOpenGapPriorityBranch
      he labels initialClock queryClock good index
    Measurable branch ∧ Measurable branch.symm ∧
      MeasurableSet branch.source ∧ MeasurableSet branch.target := by
  apply definition73PhysicalOpenGapCollisionWordRestrict_measurableData
  exact goodMeasurable.inter (MeasurableSet.disjointed
    (fun n => (definition73PhysicalOpenGapCollisionWordBranch_measurableData
      (d := d) he labels initialClock queryClock
      (definition73CollisionWordNatEnumeration M n)).2.2.1) index)

/-- Forward AND inverse volume laws on the exact priority-restricted
source/target, derived from genuine physical word volume preservation. -/
theorem measurePreserving_definition73PhysicalOpenGapPriorityBranch_both
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (goodMeasurable : MeasurableSet good)
    (index : ℕ) :
    let branch := definition73PhysicalOpenGapPriorityBranch
      he labels initialClock queryClock good index
    MeasurePreserving branch (volume.restrict branch.source) (volume.restrict branch.target) ∧
      MeasurePreserving branch.symm (volume.restrict branch.target) (volume.restrict branch.source) := by
  have gateMeasurable := goodMeasurable.inter (MeasurableSet.disjointed
    (fun n => (definition73PhysicalOpenGapCollisionWordBranch_measurableData
      (d := d) he labels initialClock queryClock
      (definition73CollisionWordNatEnumeration M n)).2.2.1) index)
  exact ⟨measurePreserving_definition73PhysicalOpenGapCollisionWordRestrict
      hd he labels initialClock queryClock _ _ gateMeasurable,
    measurePreserving_definition73PhysicalOpenGapCollisionWordRestrict_symm
      hd he labels initialClock queryClock _ _ gateMeasurable⟩

/-- Priority sources, not original word sources, are pairwise disjoint. -/
theorem pairwise_disjoint_definition73PhysicalOpenGapPriorityBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) :
    Pairwise (fun first second => Disjoint
      (definition73PhysicalOpenGapPriorityBranch he labels initialClock queryClock good first).source
      (definition73PhysicalOpenGapPriorityBranch he labels initialClock queryClock good second).source) := by
  intro first second different
  rw [definition73PhysicalOpenGapPriorityBranch_source,
    definition73PhysicalOpenGapPriorityBranch_source]
  exact (disjoint_disjointed _ different).mono Set.inter_subset_right Set.inter_subset_right

/-- The priority restriction covers EXACTLY the supplied good domain when
the original genuine word sources cover it. No source-set equality is assumed. -/
theorem iUnion_definition73PhysicalOpenGapPriorityBranch_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount))
    (covered : ∀ initial ∈ good,
      ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
        initial ∈ (definition73PhysicalOpenGapCollisionWordBranch
          he labels initialClock queryClock word).source) :
    (⋃ index : ℕ, (definition73PhysicalOpenGapPriorityBranch
      he labels initialClock queryClock good index).source) = good := by
  ext initial
  constructor
  · intro member
    obtain ⟨index, member⟩ := Set.mem_iUnion.mp member
    rw [definition73PhysicalOpenGapPriorityBranch_source] at member
    exact member.1
  · intro initialGood
    obtain ⟨word, source⟩ := covered initial initialGood
    obtain ⟨index, rfl⟩ := definition73CollisionWordNatEnumeration_surjective M word
    have inUnion : initial ∈ ⋃ n : ℕ, (definition73PhysicalOpenGapCollisionWordBranch
        he labels initialClock queryClock (definition73CollisionWordNatEnumeration M n)).source :=
      Set.mem_iUnion.mpr ⟨index, source⟩
    rw [← iUnion_disjointed] at inUnion
    obtain ⟨selected, member⟩ := Set.mem_iUnion.mp inUnion
    apply Set.mem_iUnion.mpr
    refine ⟨selected, ?_⟩
    rw [definition73PhysicalOpenGapPriorityBranch_source]
    exact ⟨initialGood, member⟩

end

end Boltzmann.Molecule
