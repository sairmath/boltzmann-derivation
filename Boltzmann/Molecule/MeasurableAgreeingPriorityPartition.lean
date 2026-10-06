module

public import Boltzmann.Molecule.MeasurablePartialEquivRestriction
public import Mathlib.Order.Disjointed
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Measurable agreeing priority branches from an AE-measurable map

This abstract analytic step implements the source partition in Appendix A,
(A.1)--(A.2), of arXiv:2408.07818v3, printed pages 186--188.

An AE-measurable selected map is covered almost everywhere by countably
many genuine measurable partial equivalences with their actual restricted
forward measure laws. Construct its measurable representative, remove a
measurable hull of the SINGLE failure set, and disjointize the measurable
branch-source/equal-output tests there. The resulting pieces are literal
extra-source restrictions of the ORIGINAL partial equivalences. They
cover exactly the constructed full-measure domain, retain the supplied
allowed domain and agree pointwise with the ACTUAL selected map.

Both restricted measure laws are derived, not added as partition premises.
A measurable diagonal is explicit. Targets need not be disjoint. Neither
raw-map measurability nor AE-measurability follows from branch coverage;
AE-measurability remains a genuine hypothesis of this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- A genuine agreeing measurable source partition, constructed from
AE-measurability and actual branch coverage. The selected map remains the
original map, never silently replaced inside its raw fibers. -/
theorem exists_measurable_agreeing_priorityBranchPartition_of_aemeasurable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableEq β]
    (μ : Measure α) (ν : Measure β) (selected : α → β)
    (selectedMeasurable : AEMeasurable selected μ)
    (allowed : Set α) (allowedFull : μ allowedᶜ = 0)
    (branches : ℕ → PartialEquiv α β)
    (data : ∀ index, Measurable (branches index) ∧ Measurable (branches index).symm ∧
      MeasurableSet (branches index).source ∧ MeasurableSet (branches index).target)
    (forward : ∀ index, MeasurePreserving (branches index)
      (μ.restrict (branches index).source) (ν.restrict (branches index).target))
    (covered : ∀ᵐ initial ∂μ, ∃ index : ℕ,
      initial ∈ (branches index).source ∧ branches index initial = selected initial) :
    ∃ (good : Set α) (gates : ℕ → Set α),
      MeasurableSet good ∧ μ goodᶜ = 0 ∧ good ⊆ allowed ∧
      (∀ index, MeasurableSet (gates index)) ∧
      let pieces := fun index => (branches index).restr (gates index)
      Pairwise (fun first second => Disjoint (pieces first).source (pieces second).source) ∧
      (⋃ index : ℕ, (pieces index).source) = good ∧
      ∀ index : ℕ,
        let piece := pieces index
        Measurable piece ∧ Measurable piece.symm ∧
        MeasurableSet piece.source ∧ MeasurableSet piece.target ∧
        MeasurePreserving piece (μ.restrict piece.source) (ν.restrict piece.target) ∧
        MeasurePreserving piece.symm (ν.restrict piece.target) (μ.restrict piece.source) ∧
        ∀ initial ∈ piece.source, piece initial = selected initial := by
  classical
  let representative := selectedMeasurable.mk selected
  let law (initial : α) : Prop :=
    initial ∈ allowed ∧ selected initial = representative initial ∧
      ∃ index : ℕ, initial ∈ (branches index).source ∧
        branches index initial = selected initial
  have lawAE : ∀ᵐ initial ∂μ, law initial := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp allowedFull,
      selectedMeasurable.ae_eq_mk, covered] with initial allowedOutside agrees hasBranch
    exact ⟨by simpa only [Set.mem_compl_iff, not_not] using allowedOutside,
      agrees, hasBranch⟩
  let bad : Set α := {initial | ¬ law initial}
  have badNull : μ bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    simpa only [bad, Set.mem_ofPred_eq, not_not] using lawAE
  let good : Set α := (toMeasurable μ bad)ᶜ
  have goodMeasurable : MeasurableSet good := (measurableSet_toMeasurable μ bad).compl
  have goodFull : μ goodᶜ = 0 := by
    change μ ((toMeasurable μ bad)ᶜ)ᶜ = 0
    rw [compl_compl, measure_toMeasurable, badNull]
  have goodLaw : ∀ initial ∈ good, law initial := by
    intro initial inside
    by_contra failure
    exact inside (subset_toMeasurable μ bad failure)
  let admitted (index : ℕ) : Set α :=
    (branches index).source ∩ {initial | representative initial = branches index initial}
  have admittedMeasurable (index : ℕ) : MeasurableSet (admitted index) :=
    (data index).2.2.1.inter
      (measurableSet_eq_fun selectedMeasurable.measurable_mk (data index).1)
  let gates (index : ℕ) : Set α := good ∩ disjointed admitted index
  have gateMeasurable (index : ℕ) : MeasurableSet (gates index) :=
    goodMeasurable.inter (MeasurableSet.disjointed admittedMeasurable index)
  have sourceEq (index : ℕ) :
      ((branches index).restr (gates index)).source = gates index := by
    change (branches index).source ∩ gates index = gates index
    apply Set.inter_eq_right.mpr
    intro initial member
    exact (disjointed_subset admitted index member.2).1
  refine ⟨good, gates, goodMeasurable, goodFull,
    fun initial inside => (goodLaw initial inside).1, gateMeasurable, ?_, ?_, ?_⟩
  · intro first second different
    rw [sourceEq, sourceEq]
    exact (disjoint_disjointed admitted different).mono
      Set.inter_subset_right Set.inter_subset_right
  · ext initial
    constructor
    · intro member
      obtain ⟨index, member⟩ := Set.mem_iUnion.mp member
      rw [sourceEq] at member
      exact member.1
    · intro inside
      obtain ⟨index, source, value⟩ := (goodLaw initial inside).2.2
      have admittedHere : initial ∈ admitted index :=
        ⟨source, (goodLaw initial inside).2.1.symm.trans value.symm⟩
      have inUnion : initial ∈ ⋃ index : ℕ, admitted index :=
        Set.mem_iUnion.mpr ⟨index, admittedHere⟩
      rw [← iUnion_disjointed] at inUnion
      obtain ⟨selectedIndex, member⟩ := Set.mem_iUnion.mp inUnion
      apply Set.mem_iUnion.mpr
      refine ⟨selectedIndex, ?_⟩
      rw [sourceEq]
      exact ⟨inside, member⟩
  · intro index
    have restrictedData := measurableData_restr
      (branches index) (data index) (gates index) (gateMeasurable index)
    have restrictedMeasure := measurePreserving_restr_both
      (branches index) (data index) (forward index) (gates index) (gateMeasurable index)
    refine ⟨restrictedData.1, restrictedData.2.1, restrictedData.2.2.1,
      restrictedData.2.2.2, restrictedMeasure.1, restrictedMeasure.2, ?_⟩
    intro initial source
    rw [sourceEq] at source
    have matched := (disjointed_subset admitted index source.2).2
    exact matched.symm.trans (goodLaw initial source.1).2.1.symm

end

end Boltzmann.Molecule
