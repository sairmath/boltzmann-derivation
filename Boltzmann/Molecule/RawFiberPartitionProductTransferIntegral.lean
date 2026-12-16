module

public import Boltzmann.Molecule.RawFiberPartitionTransferIntegral
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exact raw transfer with an unchanged complementary coordinate

Lift the same genuine countable branch partition by the identity on the
complement. The source domain, discarded null image and both restricted
measure laws are transported explicitly. Applying the existing raw-fiber
integral theorem then covers arbitrary coupled signed L1 densities, with
no tensor-product restriction or exchange of unproved integrals.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
open Classical MeasureTheory Set
noncomputable section

/-- A genuine native raw-transfer partition gives exact signed and
absolute transfer laws with an arbitrary unchanged complementary factor. -/
theorem rawFiber_product_transfer_integrable_and_integral_of_full_branchPartition
    {α β R : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace R]
    (μ : Measure α) (ν : Measure β) (ρ : Measure R)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (selected : α → β) (good : Set α) (goodFull : μ goodᶜ = 0)
    (branches : ℕ → PartialEquiv α β)
    (data : ∀ index, Measurable (branches index) ∧ Measurable (branches index).symm ∧
      MeasurableSet (branches index).source ∧ MeasurableSet (branches index).target)
    (forward : ∀ index, MeasurePreserving (branches index)
      (μ.restrict (branches index).source) (ν.restrict (branches index).target))
    (inverse : ∀ index, MeasurePreserving (branches index).symm
      (ν.restrict (branches index).target) (μ.restrict (branches index).source))
    (disjoint : Pairwise (fun first second => Disjoint (branches first).source (branches second).source))
    (union : (⋃ index : ℕ, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source → branches index initial = selected initial)
    (discardedImageNull : ν (selected '' goodᶜ) = 0)
    (density : α × R → ℝ) (inputL1 : Integrable density (μ.prod ρ)) :
    let update := fun initial : α × R => (selected initial.1, initial.2)
    (∀ᵐ output ∂(ν.prod ρ), Summable
      (fun initial : {initial // update initial = output} => |density initial.1|)) ∧
      Integrable (fun output => ∑' initial : {initial // update initial = output}, density initial.1) (ν.prod ρ) ∧
      (∫ output, (∑' initial : {initial // update initial = output}, density initial.1) ∂(ν.prod ρ)) =
        ∫ initial, density initial ∂(μ.prod ρ) ∧
      Integrable (fun output => ∑' initial : {initial // update initial = output}, |density initial.1|) (ν.prod ρ) ∧
      (∫ output, (∑' initial : {initial // update initial = output}, |density initial.1|) ∂(ν.prod ρ)) =
        ∫ initial, |density initial| ∂(μ.prod ρ) := by
  let update := fun initial : α × R => (selected initial.1, initial.2)
  let whole : Set (α × R) := good ×ˢ univ
  let lifted := fun index => (branches index).prod (PartialEquiv.refl R)
  have complement : wholeᶜ = goodᶜ ×ˢ (univ : Set R) := by
    ext point
    simp only [whole, mem_compl_iff, mem_prod, mem_univ, and_true]
  have wholeFull : (μ.prod ρ) wholeᶜ = 0 := by
    rw [complement, Measure.prod_prod, goodFull, zero_mul]
  have liftedData (index : ℕ) : Measurable (lifted index) ∧ Measurable (lifted index).symm ∧
      MeasurableSet (lifted index).source ∧ MeasurableSet (lifted index).target := by
    refine ⟨?_, ?_, (data index).2.2.1.prod MeasurableSet.univ,
      (data index).2.2.2.prod MeasurableSet.univ⟩
    · exact ((data index).1.comp measurable_fst).prodMk measurable_snd
    · exact ((data index).2.1.comp measurable_fst).prodMk measurable_snd
  have liftedForward (index : ℕ) : MeasurePreserving (lifted index)
      ((μ.prod ρ).restrict (lifted index).source) ((ν.prod ρ).restrict (lifted index).target) := by
    change MeasurePreserving (Prod.map (branches index) id)
      ((μ.prod ρ).restrict ((branches index).source ×ˢ univ))
      ((ν.prod ρ).restrict ((branches index).target ×ˢ univ))
    rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ]
    exact (forward index).prod (MeasurePreserving.id ρ)
  have liftedInverse (index : ℕ) : MeasurePreserving (lifted index).symm
      ((ν.prod ρ).restrict (lifted index).target) ((μ.prod ρ).restrict (lifted index).source) := by
    change MeasurePreserving (Prod.map (branches index).symm id)
      ((ν.prod ρ).restrict ((branches index).target ×ˢ univ))
      ((μ.prod ρ).restrict ((branches index).source ×ˢ univ))
    rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ]
    exact (inverse index).prod (MeasurePreserving.id ρ)
  have liftedDisjoint : Pairwise (fun first second =>
      Disjoint (lifted first).source (lifted second).source) := by
    intro first second different
    apply Set.disjoint_left.mpr
    intro point inFirst inSecond
    exact Set.disjoint_left.mp (disjoint different) inFirst.1 inSecond.1
  have liftedUnion : (⋃ index : ℕ, (lifted index).source) = whole := by
    ext point
    change (point ∈ ⋃ index : ℕ, (branches index).source ×ˢ (univ : Set R)) ↔ point ∈ good ×ˢ univ
    simp only [mem_iUnion, mem_prod, mem_univ, and_true]
    exact (Set.mem_iUnion.symm.trans (by rw [union]))
  have liftedAgrees (index : ℕ) (initial : α × R) (inside : initial ∈ (lifted index).source) :
      lifted index initial = update initial := by
    exact Prod.ext (agrees index initial.1 inside.1) rfl
  have discardedNull : (ν.prod ρ) (update '' wholeᶜ) = 0 := by
    apply measure_mono_null (t := (selected '' goodᶜ) ×ˢ (univ : Set R)) ?_ ?_
    · rintro output ⟨initial, outside, rfl⟩
      have nativeOutside : initial.1 ∈ goodᶜ := by
        rw [complement] at outside
        exact outside.1
      exact ⟨⟨initial.1, nativeOutside, rfl⟩, mem_univ _⟩
    · rw [Measure.prod_prod, discardedImageNull, zero_mul]
  exact rawFiber_transfer_integrable_and_integral_of_full_branchPartition
    (μ.prod ρ) (ν.prod ρ) update whole wholeFull lifted liftedData liftedForward liftedInverse
    liftedDisjoint liftedUnion liftedAgrees discardedNull density inputL1

end
end Boltzmann.Molecule
