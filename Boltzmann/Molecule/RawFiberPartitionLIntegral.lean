module

public import Boltzmann.Molecule.PartialEquivSourceFiberLIntegral
public import Boltzmann.HardSphere.ExtendedAERawFiberEquivalence

/-!
# Nonnegative raw-fiber integrals on the existing full branch partition

Use the same raw-to-good and good-to-sigma fiber equivalences, preserving
each original initial point. For nonnegative extended weights, Tonelli
requires no finite-integral or absolute-convergence assumption. Genuine
source disjointness and inverse restricted-volume laws give the exact
input integral, including infinite values. No partition is postulated by
the later physical consumer: it reuses the proved collision-word partition.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The literal full raw-fiber nonnegative sum is AE measurable and has
exactly the original initial integral. Both may have infinite values. -/
theorem rawFiber_aemeasurable_and_lintegral_of_full_branchPartition
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (selected : α → β)
    (good : Set α) (goodFull : μ goodᶜ = 0)
    (branches : ℕ → PartialEquiv α β)
    (sourcesMeasurable : ∀ index, MeasurableSet (branches index).source)
    (targetsMeasurable : ∀ index, MeasurableSet (branches index).target)
    (inverse : ∀ index, MeasurePreserving (branches index).symm
      (ν.restrict (branches index).target) (μ.restrict (branches index).source))
    (disjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (union : (⋃ index : ℕ, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (discardedImageNull : ν (selected '' goodᶜ) = 0)
    (weight : α → ℝ≥0∞) (measurable : AEMeasurable weight μ) :
    AEMeasurable (fun output =>
      ∑' initial : {initial // selected initial = output}, weight initial.1) ν ∧
      (∫⁻ output, ∑' initial : {initial // selected initial = output}, weight initial.1 ∂ν) =
        ∫⁻ initial, weight initial ∂μ := by
  let terms := fun (index : ℕ) (output : β) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, weight initial.1
  have termsMeasurable : ∀ index, AEMeasurable (terms index) ν := fun index =>
    aemeasurable_tsum_ennreal_partialEquivSourceFiber (branches index)
      (targetsMeasurable index) (inverse index) weight measurable.restrict
  have rawEq : (fun output =>
      ∑' initial : {initial // selected initial = output}, weight initial.1) =ᵐ[ν]
        fun output => ∑' index, terms index output := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp discardedImageNull] with output outside
    let rawEquiv := selectedMapRawFiberEquivGoodFiber selected good output outside
    let branchEquiv := selectedMapGoodFiberEquivSigma
      selected good branches disjoint union agrees output
    let equiv := rawEquiv.trans branchEquiv
    have reader : ∀ initial, (equiv initial).2.1 = initial.1 := by
      intro initial
      exact (selectedMapGoodFiberEquivSigma_apply_val
        selected good branches disjoint union agrees output (rawEquiv initial)).trans
        (selectedMapRawFiberEquivGoodFiber_apply_val selected good output outside initial)
    calc
      (∑' initial : {initial // selected initial = output}, weight initial.1) =
          ∑' initial : {initial // selected initial = output}, weight (equiv initial).2.1 :=
        tsum_congr (fun initial => congrArg weight (reader initial).symm)
      _ = ∑' initial : (Σ index, PartialEquivSourceFiber (branches index) output),
            weight initial.2.1 := equiv.tsum_eq (fun initial => weight initial.2.1)
      _ = ∑' index, terms index output := ENNReal.tsum_sigma' _
  refine ⟨(AEMeasurable.tsum termsMeasurable).congr rawEq.symm, ?_⟩
  rw [lintegral_congr_ae rawEq, lintegral_tsum termsMeasurable]
  calc
    (∑' index, ∫⁻ output, terms index output ∂ν) =
        ∑' index, ∫⁻ initial in (branches index).source, weight initial ∂μ :=
      tsum_congr (fun index => lintegral_tsum_ennreal_partialEquivSourceFiber
        (branches index) (targetsMeasurable index) (inverse index) weight measurable.restrict)
    _ = ∫⁻ initial in ⋃ index, (branches index).source, weight initial ∂μ :=
      (lintegral_iUnion sourcesMeasurable disjoint weight).symm
    _ = ∫⁻ initial, weight initial ∂μ := by
      rw [union, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr goodFull)]

end
end Boltzmann.Molecule
