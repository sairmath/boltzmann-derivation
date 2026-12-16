module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Data.Countable.Basic

/-!
# Exact good-domain fibers as a sigma of genuine branch fibers

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1), printed pages 30 and 187. This is a set-theoretic utility for
an ACTUALLY proved source partition and pointwise map agreement.
The original input point is preserved in both directions of the fiber
equivalence; the branch index records only its unique source piece.

Every individual branch fiber is a subsingleton by injectivity ON the
partial-equivalence source. A countable index family therefore gives a
countable sigma fiber and good-domain fiber, even when the full input
space is uncountable. No finiteness of the combined fiber, summability
of arbitrary real densities, measurability, desired integral law or
replacement of a full raw fiber by a good-domain fiber is asserted.
Actual dynamical consumers must derive the partition and agreement and
separately justify any removal of exceptional inputs by null images.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Set

noncomputable section

variable {α β ι : Type*}

/-- The literal selected-map fiber restricted to its stated good domain. -/
def SelectedMapGoodFiber (selected : α → β) (good : Set α) (output : β) :=
  {initial : α // initial ∈ good ∧ selected initial = output}

/-- The literal source-restricted fiber of a genuine partial equivalence. -/
def PartialEquivSourceFiber (branch : PartialEquiv α β) (output : β) :=
  {initial : α // initial ∈ branch.source ∧ branch initial = output}

/-- Only genuine source injectivity is used, never injectivity of the
totalized branch function away from its domain. -/
theorem subsingleton_partialEquivSourceFiber (branch : PartialEquiv α β) (output : β) :
    Subsingleton (PartialEquivSourceFiber branch output) := by
  refine ⟨?_⟩
  intro first second
  apply Subtype.ext
  exact branch.injOn first.property.1 second.property.1
    (first.property.2.trans second.property.2.symm)

/-- Exact fiber reindexing for a proved source partition and map agreement.
The forward direction finds the unique source index; the inverse simply
forgets that index and retains the SAME original initial point. -/
def selectedMapGoodFiberEquivSigma
    (selected : α → β) (good : Set α) (branches : ι → PartialEquiv α β)
    (sourceDisjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (sourceUnion : (⋃ index, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (output : β) :
    SelectedMapGoodFiber selected good output ≃
      Σ index, PartialEquivSourceFiber (branches index) output := by
  let combine : (Σ index, PartialEquivSourceFiber (branches index) output) →
      SelectedMapGoodFiber selected good output := fun entry =>
    ⟨entry.2.1, by
      rw [← sourceUnion]
      exact Set.mem_iUnion.mpr ⟨entry.1, entry.2.property.1⟩,
      (agrees entry.1 entry.2.1 entry.2.property.1).symm.trans entry.2.property.2⟩
  have bijective : Function.Bijective combine := by
    constructor
    · intro first second equal
      rcases first with ⟨firstIndex, firstPoint⟩
      rcases second with ⟨secondIndex, secondPoint⟩
      have value : firstPoint.1 = secondPoint.1 := congrArg Subtype.val equal
      have indexEq : firstIndex = secondIndex := by
        by_contra different
        have otherSource : firstPoint.1 ∈ (branches secondIndex).source := by
          rw [value]
          exact secondPoint.property.1
        exact Set.disjoint_left.mp (sourceDisjoint different) firstPoint.property.1 otherSource
      cases indexEq
      have pointEq : firstPoint = secondPoint := Subtype.ext value
      cases pointEq
      rfl
    · intro point
      have inUnion : point.1 ∈ ⋃ index, (branches index).source := by
        rw [sourceUnion]
        exact point.property.1
      obtain ⟨index, member⟩ := Set.mem_iUnion.mp inUnion
      let branchPoint : PartialEquivSourceFiber (branches index) output :=
        ⟨point.1, member, (agrees index point.1 member).trans point.property.2⟩
      refine ⟨⟨index, branchPoint⟩, ?_⟩
      apply Subtype.ext
      rfl
  exact (Equiv.ofBijective combine bijective).symm

/-- The inverse fiber equivalence literally forgets only the branch index. -/
theorem selectedMapGoodFiberEquivSigma_symm_apply_val
    (selected : α → β) (good : Set α) (branches : ι → PartialEquiv α β)
    (sourceDisjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (sourceUnion : (⋃ index, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (output : β) (entry : Σ index, PartialEquivSourceFiber (branches index) output) :
    ((selectedMapGoodFiberEquivSigma selected good branches
      sourceDisjoint sourceUnion agrees output).symm entry).1 = entry.2.1 := rfl

/-- Selecting the unique branch never replaces or relabels the input point. -/
theorem selectedMapGoodFiberEquivSigma_apply_val
    (selected : α → β) (good : Set α) (branches : ι → PartialEquiv α β)
    (sourceDisjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (sourceUnion : (⋃ index, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (output : β) (point : SelectedMapGoodFiber selected good output) :
    ((selectedMapGoodFiberEquivSigma selected good branches
      sourceDisjoint sourceUnion agrees output point).2).1 = point.1 := by
  let equiv := selectedMapGoodFiberEquivSigma selected good branches
    sourceDisjoint sourceUnion agrees output
  have reader : (equiv.symm (equiv point)).1 = (equiv point).2.1 := rfl
  simpa only [Equiv.symm_apply_apply] using reader.symm

/-- Arbitrary density values agree under the exact point-preserving
fiber equivalence, without a summability or measurability premise. -/
theorem selectedMapGoodFiberEquivSigma_apply_value
    {γ : Type*} (selected : α → β) (good : Set α) (branches : ι → PartialEquiv α β)
    (sourceDisjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (sourceUnion : (⋃ index, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (output : β) (density : α → γ) (point : SelectedMapGoodFiber selected good output) :
    density ((selectedMapGoodFiberEquivSigma selected good branches
      sourceDisjoint sourceUnion agrees output point).2).1 = density point.1 :=
  congrArg density (selectedMapGoodFiberEquivSigma_apply_val selected good branches
    sourceDisjoint sourceUnion agrees output point)

/-- A countable family of source-injective branches has a countable sigma
fiber; the ambient input carrier itself need not be countable. -/
theorem countable_sigmaPartialEquivSourceFiber [Countable ι]
    (branches : ι → PartialEquiv α β) (output : β) :
    Countable (Σ index, PartialEquivSourceFiber (branches index) output) := by
  letI (index : ι) : Subsingleton (PartialEquivSourceFiber (branches index) output) :=
    subsingleton_partialEquivSourceFiber (branches index) output
  infer_instance

/-- A genuine countable source partition yields a countable GOOD-domain
fiber, not a finite fiber and not an automatically summable real series. -/
theorem countable_selectedMapGoodFiber [Countable ι]
    (selected : α → β) (good : Set α) (branches : ι → PartialEquiv α β)
    (sourceDisjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (sourceUnion : (⋃ index, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (output : β) : Countable (SelectedMapGoodFiber selected good output) := by
  letI := countable_sigmaPartialEquivSourceFiber branches output
  exact Countable.of_equiv (Σ index, PartialEquivSourceFiber (branches index) output)
    (selectedMapGoodFiberEquivSigma selected good branches
      sourceDisjoint sourceUnion agrees output).symm

end

end Boltzmann.Molecule
