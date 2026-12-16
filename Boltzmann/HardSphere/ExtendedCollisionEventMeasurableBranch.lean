module

public import Boltzmann.HardSphere.ExtendedAEPriorityBranchPartition
public import Mathlib.Logic.Equiv.Option

/-!
# Measurable collision-event readers on genuine physical word branches

Locked source: arXiv:2408.07818v3, Definitions 3.7, 4.1 and 7.3,
and the complete Appendix A proof of Proposition 4.5, printed pages
27, 35, 64 and 186--188.

The event time at each fixed rank is evaluated after the literal preceding
collision updates. Ordered line pairs are sent through the original physical
labeling before their orientation is forgotten. Measurability of a selected
word is obtained from measurable, disjoint priority cells.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory Set

noncomputable section

/-- Every subset of the finite physical unordered-pair carrier is measurable. -/
instance distinctParticlePairMeasurableSpace (N : ℕ) :
    MeasurableSpace (DistinctParticlePair N) := ⊤

/-- Forgetting the order after applying the physical labeling is measurable
from the discrete finite ordered-line-pair carrier. -/
theorem measurable_definition73PhysicalUnorderedPair
    {M : RawIncidence} (labels : NormalizedLineLabeling M) :
    @Measurable {pair : M.Line × M.Line // pair.1 ≠ pair.2}
      (DistinctParticlePair M.lineCount) ⊤ inferInstance
      (fun pair => distinctParticlePair (labels pair.1.1) (labels pair.1.2)
        (fun h => pair.2 (labels.injective h))) :=
  fun _ _ => trivial

/-- Optional physical events carry the ordinary disjoint-sum measurable
structure: a real time and a finite physical pair, or the absent-event point. -/
instance collisionEventOptionMeasurableSpace (N : ℕ) :
    MeasurableSpace (Option (ℝ × DistinctParticlePair N)) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, 0} (ℝ × DistinctParticlePair N))
    inferInstance

/-- Inserting an actual event into the optional-event carrier is measurable. -/
theorem measurable_collisionEvent_some (N : ℕ) :
    Measurable (some : (ℝ × DistinctParticlePair N) →
      Option (ℝ × DistinctParticlePair N)) := by
  apply measurable_comap_iff.mpr
  simpa only [Function.comp_def, Equiv.optionEquivSumPUnit_some] using
    (measurable_inl : Measurable
      (Sum.inl : (ℝ × DistinctParticlePair N) → (ℝ × DistinctParticlePair N) ⊕ PUnit))

/-- Glue countably many measurable functions on pairwise disjoint measurable
cells, with the stated constant value outside their union. -/
theorem exists_measurable_of_disjoint_cells
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (cells : ℕ → Set A) (hMeas : ∀ n, MeasurableSet (cells n))
    (hDisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (values : ℕ → A → B) (hValues : ∀ n, Measurable (values n))
    (outside : B) :
    ∃ f : A → B, Measurable f ∧
      (∀ n, EqOn f (values n) (cells n)) ∧
      ∀ x, (∀ n, x ∉ cells n) → f x = outside := by
  classical
  obtain ⟨f, hf, hagree⟩ := exists_measurable_piecewise cells hMeas values hValues (by
    intro i j hij x hx
    exact False.elim (Set.disjoint_left.mp (hDisjoint hij) hx.1 hx.2))
  refine ⟨(⋃ n, cells n).piecewise f (fun _ => outside),
    hf.piecewise (MeasurableSet.iUnion hMeas) measurable_const, ?_, ?_⟩
  · intro n x hx
    rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_iUnion.mpr ⟨n, hx⟩)]
    exact hagree n hx
  · intro x hx
    exact Set.piecewise_eq_of_notMem _ _ _
      (by simpa only [Set.mem_iUnion, not_exists] using hx)

/-- The rank-th event of a literal word, with the actual recursively updated
line tuple and its physical unordered pair. An exhausted word returns none. -/
def definition73ActualCollisionWordEvent
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) :
    List {pair : M.Line × M.Line // pair.1 ≠ pair.2} → ℕ →
      Definition73LinePhaseConfiguration d M →
        Option (ℝ × DistinctParticlePair M.lineCount)
  | [], _, _ => none
  | pair :: _, 0, phases => some
      (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2),
        distinctParticlePair (labels pair.1.1) (labels pair.1.2)
          (fun h => pair.2 (labels.injective h)))
  | pair :: word, rank + 1, phases =>
      definition73ActualCollisionWordEvent he labels word rank
        (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases)

@[simp]
theorem definition73ActualCollisionWordEvent_nil
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (rank : ℕ)
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordEvent he labels [] rank phases = none := rfl

@[simp]
theorem definition73ActualCollisionWordEvent_cons_zero
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (pair : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordEvent he labels (pair :: word) 0 phases = some
      (definition73ActualCollisionContactTime epsilon (phases pair.1.1, phases pair.1.2),
        distinctParticlePair (labels pair.1.1) (labels pair.1.2)
          (fun h => pair.2 (labels.injective h))) := rfl

@[simp]
theorem definition73ActualCollisionWordEvent_cons_succ
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (pair : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (rank : ℕ) (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordEvent he labels (pair :: word) (rank + 1) phases =
      definition73ActualCollisionWordEvent he labels word rank
        (definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2 phases) := rfl

/-- The literal word reader is absent exactly when the rank has exhausted
the word. This depends only on the word length, not on any source gate. -/
theorem definition73ActualCollisionWordEvent_eq_none_iff
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (rank : ℕ) (phases : Definition73LinePhaseConfiguration d M) :
    definition73ActualCollisionWordEvent he labels word rank phases = none ↔
      word.length ≤ rank := by
  induction word generalizing rank phases with
  | nil => simp [definition73ActualCollisionWordEvent]
  | cons pair word ih =>
      cases rank <;> simp [definition73ActualCollisionWordEvent, ih]

/-- Every rank beyond the literal word returns the absent-event value. -/
theorem definition73ActualCollisionWordEvent_none_of_length_le
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (rank : ℕ) (phases : Definition73LinePhaseConfiguration d M)
    (exhausted : word.length ≤ rank) :
    definition73ActualCollisionWordEvent he labels word rank phases = none :=
  (definition73ActualCollisionWordEvent_eq_none_iff he labels word rank phases).2 exhausted

/-- Fixed-word event readers are measurable in every original line phase. -/
theorem measurable_definition73ActualCollisionWordEvent
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (rank : ℕ) :
    Measurable (definition73ActualCollisionWordEvent (d := d) he labels word rank) := by
  induction word generalizing rank with
  | nil => exact measurable_const
  | cons pair word ih =>
      cases rank with
      | zero =>
          apply (measurable_collisionEvent_some M.lineCount).comp
          exact (((measurable_definition73ActualCollisionContactTime epsilon).comp
            ((measurable_pi_apply pair.1.1).prodMk (measurable_pi_apply pair.1.2))).prodMk
              measurable_const)
      | succ rank =>
          exact (ih rank).comp
            (measurable_definition73ActualCollisionBranch he pair.1.1 pair.1.2 pair.2)

/-- A fixed-word event reader on the original physical initial configuration,
using that word's own initial clock chart. -/
def definition73PhysicalCollisionWordEvent
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (rank : ℕ)
    (initial : Configuration d M.lineCount) :
    Option (ℝ × DistinctParticlePair M.lineCount) :=
  definition73ActualCollisionWordEvent he labels word rank
    (definition73PhysicalLineClockMeasurableEquiv labels initialClock initial)

/-- Each fixed-rank physical event is Borel measurable in the full original
configuration; its selected time is never replaced by an independent input. -/
theorem measurable_definition73PhysicalCollisionWordEvent
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) (rank : ℕ) :
    Measurable (definition73PhysicalCollisionWordEvent (d := d)
      he labels initialClock word rank) :=
  (measurable_definition73ActualCollisionWordEvent he labels word rank).comp
    (definition73PhysicalLineClockMeasurableEquiv labels initialClock).measurable

/-- Priority-word indices have a measurable total readout, using code `n+1`
on the n-th source and zero outside the good domain. No measurable selection
of a word is assumed: countable disjoint measurable sources construct it. -/
theorem exists_measurable_definition73PriorityBranchCode
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (hgood : MeasurableSet good) :
    ∃ code : Configuration d M.lineCount → ℕ, Measurable code ∧
      (∀ index, ∀ initial ∈ (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source, code initial = index + 1) ∧
      ∀ initial ∉ good, code initial = 0 := by
  let cells := fun index => (definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index).source
  have cellMeasurable : ∀ index, MeasurableSet (cells index) := fun index =>
    (definition73PhysicalOpenGapPriorityBranch_measurableData
      he labels initialClock queryClock good hgood index).2.2.1
  obtain ⟨code, measurableCode, onCell, outside⟩ :=
    exists_measurable_of_disjoint_cells cells cellMeasurable
      (pairwise_disjoint_definition73PhysicalOpenGapPriorityBranch_source
        he labels initialClock queryClock good)
      (fun index _ => index + 1) (fun _ => measurable_const) 0
  refine ⟨code, measurableCode, onCell, ?_⟩
  intro initial hnotGood
  apply outside initial
  intro index hcell
  change initial ∈ (definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index).source at hcell
  rw [definition73PhysicalOpenGapPriorityBranch_source] at hcell
  exact hnotGood hcell.1

/-- A measurable total optional event reader obtained from the genuine
priority partition. On every source it reads that same original word, clock
chart and physical pair. No actual-event identification is an input. -/
theorem exists_measurable_definition73PriorityCollisionEvent
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (good : Set (Configuration d M.lineCount)) (hgood : MeasurableSet good)
    (rank : ℕ) :
    ∃ reader : Configuration d M.lineCount →
        Option (ℝ × DistinctParticlePair M.lineCount), Measurable reader ∧
      (∀ index, ∀ initial ∈ (definition73PhysicalOpenGapPriorityBranch
        he labels initialClock queryClock good index).source,
        reader initial = definition73PhysicalCollisionWordEvent he labels initialClock
          (definition73CollisionWordNatEnumeration M index) rank initial) ∧
      ∀ initial ∉ good, reader initial = none := by
  let cells := fun index => (definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index).source
  have cellMeasurable : ∀ index, MeasurableSet (cells index) := fun index =>
    (definition73PhysicalOpenGapPriorityBranch_measurableData
      he labels initialClock queryClock good hgood index).2.2.1
  obtain ⟨reader, measurableReader, onCell, outside⟩ :=
    exists_measurable_of_disjoint_cells cells cellMeasurable
      (pairwise_disjoint_definition73PhysicalOpenGapPriorityBranch_source
        he labels initialClock queryClock good)
      (fun index => definition73PhysicalCollisionWordEvent he labels initialClock
        (definition73CollisionWordNatEnumeration M index) rank)
      (fun index => measurable_definition73PhysicalCollisionWordEvent
        he labels initialClock (definition73CollisionWordNatEnumeration M index) rank) none
  refine ⟨reader, measurableReader, onCell, ?_⟩
  intro initial hnotGood
  apply outside initial
  intro index hcell
  change initial ∈ (definition73PhysicalOpenGapPriorityBranch
    he labels initialClock queryClock good index).source at hcell
  rw [definition73PhysicalOpenGapPriorityBranch_source] at hcell
  exact hnotGood hcell.1

end

end Boltzmann.HardSphere
