module

public import Boltzmann.Molecule.MeasurablePartialEquivBranchSeries
public import Boltzmann.HardSphere.ExtendedAERawFiberEquivalence
public import Boltzmann.Molecule.SigmaBranchFiberSummability

/-!
# Exact raw-fiber integrals from the same genuine full-domain partition

Locked source: arXiv:2408.07818v3, equation (3.4) and Appendix A
(A.1)--(A.2), printed pages 30 and 187. On ONE supplied full-domain
partition, the actual source-fiber branch series has proved absolute
convergence and integral laws. The image of the discarded initial
complement is explicitly null. Outside that image, the FULL raw fiber is
equivalent to the good fiber and then to the sigma of those SAME branch
fibers. Both readers keep the original input point.

This proves actual raw absolute summability almost everywhere, signed and
absolute-density integrability and their exact integrals. No independently
selected good domain is substituted, no aggregate cancellation supplies
termwise facts, and no everywhere summability or finite fiber is claimed.
The data are abstract geometric premises, later constructed for the
conditional actual T consumer; they are not new project axioms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- The literal full raw-fiber transfer, with actual convergence and both
integral formulas, derived from ONE genuine source partition and the
null image of its discarded complement. -/
theorem rawFiber_transfer_integrable_and_integral_of_full_branchPartition
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (selected : α → β)
    (good : Set α) (goodFull : μ goodᶜ = 0)
    (branches : ℕ → PartialEquiv α β)
    (data : ∀ index, Measurable (branches index) ∧ Measurable (branches index).symm ∧
      MeasurableSet (branches index).source ∧ MeasurableSet (branches index).target)
    (forward : ∀ index, MeasurePreserving (branches index)
      (μ.restrict (branches index).source) (ν.restrict (branches index).target))
    (inverse : ∀ index, MeasurePreserving (branches index).symm
      (ν.restrict (branches index).target) (μ.restrict (branches index).source))
    (disjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (union : (⋃ index : ℕ, (branches index).source) = good)
    (agrees : ∀ index initial, initial ∈ (branches index).source →
      branches index initial = selected initial)
    (discardedImageNull : ν (selected '' goodᶜ) = 0)
    (f : α → ℝ) (hf : Integrable f μ) :
    (∀ᵐ output ∂ν, Summable
      (fun initial : {initial // selected initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // selected initial = output}, f initial.1) ν ∧
      (∫ output, (∑' initial : {initial // selected initial = output}, f initial.1) ∂ν) =
        ∫ initial, f initial ∂μ ∧
      Integrable (fun output =>
        ∑' initial : {initial // selected initial = output}, |f initial.1|) ν ∧
      (∫ output, (∑' initial : {initial // selected initial = output}, |f initial.1|) ∂ν) =
        ∫ initial, |f initial| ∂μ := by
  let terms := fun (index : ℕ) (output : β) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, f initial.1
  let absoluteTerms := fun (index : ℕ) (output : β) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, |f initial.1|
  have full : μ (⋃ index : ℕ, (branches index).source)ᶜ = 0 := by
    rw [union]
    exact goodFull
  have laws := branchSeries_integrable_and_integral_of_disjoint_full_sources
    μ ν branches data forward inverse disjoint full f hf
  have normReader (index : ℕ) (output : β) :
      ‖terms index output‖ = absoluteTerms index output := by
    simpa only [Real.norm_eq_abs] using
      abs_tsum_partialEquivSourceFiber (branches index) f output
  have fiberLaws : ∀ᵐ output ∂ν,
      Summable (fun initial : {initial // selected initial = output} => |f initial.1|) ∧
      (∑' initial : {initial // selected initial = output}, f initial.1) =
        ∑' index, terms index output ∧
      (∑' initial : {initial // selected initial = output}, |f initial.1|) =
        ∑' index, ‖terms index output‖ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp discardedImageNull, laws.1]
      with output outside normSummable
    let rawEquiv := selectedMapRawFiberEquivGoodFiber selected good output outside
    let branchEquiv := selectedMapGoodFiberEquivSigma
      selected good branches disjoint union agrees output
    let equiv := rawEquiv.trans branchEquiv
    have reader : ∀ initial, (equiv initial).2.1 = initial.1 := by
      intro initial
      exact (selectedMapGoodFiberEquivSigma_apply_val
        selected good branches disjoint union agrees output (rawEquiv initial)).trans
        (selectedMapRawFiberEquivGoodFiber_apply_val selected good output outside initial)
    have absoluteSummable : Summable (fun index => absoluteTerms index output) :=
      normSummable.congr (fun index => normReader index output)
    refine ⟨summable_abs_of_equivSigmaPartialEquivSourceFiber
      branches f output equiv Subtype.val reader absoluteSummable,
      tsum_of_equivSigmaPartialEquivSourceFiber_eq_iterated
        branches f output equiv Subtype.val reader absoluteSummable, ?_⟩
    calc
      (∑' initial : {initial // selected initial = output}, |f initial.1|) =
          ∑' index, absoluteTerms index output :=
        tsum_of_equivSigmaPartialEquivSourceFiber_eq_iterated
          branches (fun initial => |f initial|) output equiv Subtype.val reader
          (by simpa only [abs_abs] using absoluteSummable)
      _ = ∑' index, ‖terms index output‖ :=
        tsum_congr (fun index => (normReader index output).symm)
  have signedEq := fiberLaws.mono (fun _ law => law.2.1)
  have absoluteEq := fiberLaws.mono (fun _ law => law.2.2)
  refine ⟨fiberLaws.mono (fun _ law => law.1),
    laws.2.1.congr (Filter.EventuallyEq.symm signedEq),
    (integral_congr_ae signedEq).trans laws.2.2.1,
    laws.2.2.2.1.congr (Filter.EventuallyEq.symm absoluteEq), ?_⟩
  exact (integral_congr_ae absoluteEq).trans
    (by simpa only [Real.norm_eq_abs] using laws.2.2.2.2)

end

end Boltzmann.Molecule
