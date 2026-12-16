module

public import Boltzmann.Molecule.MeasurablePartialEquivSourceTransfer
public import Boltzmann.Molecule.IntegrableBranchSeries

/-!
# Integrable series from genuine disjoint full-domain branch sources

This abstract form of Appendix A (A.1)--(A.2), arXiv:2408.07818v3,
printed page 187, retains the original input and output measures.
Single-branch exact source-fiber integral laws, pairwise DISJOINT SOURCES
and full source coverage derive summability of branch norm integrals from
the original integrable density. Tonelli then gives output-AE absolute
convergence, integrability and both actual integral identities.

No disjoint-target assertion is made. The sum of branch norms is NOT
replaced by the norm of the signed aggregate. All partition and measure
premises are explicit geometric data; the actual dynamical consumer must
supply its constructed branches rather than assume the analytic result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- Actual branch-series convergence and integral preservation follow
from source disjointness, full source coverage and genuine volume laws.
No summability or integral-preservation conclusion is a hypothesis. -/
theorem branchSeries_integrable_and_integral_of_disjoint_full_sources
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (branches : ℕ → PartialEquiv α β)
    (data : ∀ index, Measurable (branches index) ∧ Measurable (branches index).symm ∧
      MeasurableSet (branches index).source ∧ MeasurableSet (branches index).target)
    (forward : ∀ index, MeasurePreserving (branches index)
      (μ.restrict (branches index).source) (ν.restrict (branches index).target))
    (inverse : ∀ index, MeasurePreserving (branches index).symm
      (ν.restrict (branches index).target) (μ.restrict (branches index).source))
    (disjoint : Pairwise (fun first second =>
      Disjoint (branches first).source (branches second).source))
    (full : μ (⋃ index : ℕ, (branches index).source)ᶜ = 0)
    (f : α → ℝ) (hf : Integrable f μ) :
    let terms := fun (index : ℕ) (output : β) =>
      ∑' initial : PartialEquivSourceFiber (branches index) output, f initial.1
    (∀ᵐ output ∂ν, Summable (fun index => ‖terms index output‖)) ∧
      Integrable (fun output => ∑' index, terms index output) ν ∧
      (∫ output, ∑' index, terms index output ∂ν) = ∫ initial, f initial ∂μ ∧
      Integrable (fun output => ∑' index, ‖terms index output‖) ν ∧
      (∫ output, ∑' index, ‖terms index output‖ ∂ν) = ∫ initial, ‖f initial‖ ∂μ := by
  let terms := fun (index : ℕ) (output : β) =>
    ∑' initial : PartialEquivSourceFiber (branches index) output, f initial.1
  have sourcesMeasurable : ∀ index, MeasurableSet (branches index).source :=
    fun index => (data index).2.2.1
  have sourceAE : ∀ᵐ initial ∂μ, initial ∈ ⋃ index : ℕ, (branches index).source :=
    ae_iff.mpr full
  have fullIntegral (density : α → ℝ) :
      (∫ initial in ⋃ index : ℕ, (branches index).source, density initial ∂μ) =
        ∫ initial, density initial ∂μ := by
    rw [Measure.restrict_eq_self_of_ae_mem sourceAE]
  have termIntegrable : ∀ index, Integrable (terms index) ν := by
    intro index
    exact (integrable_tsum_partialEquivSourceFiber_iff_of_measurePreserving
      (branches index) (data index) (forward index) (inverse index) f).mpr hf.integrableOn
  have termIntegral (index : ℕ) :
      (∫ output, terms index output ∂ν) = ∫ initial in (branches index).source, f initial ∂μ :=
    integral_tsum_partialEquivSourceFiber_of_measurePreserving
      (branches index) (data index) (forward index) (inverse index) f
  have normIntegral (index : ℕ) :
      (∫ output, ‖terms index output‖ ∂ν) =
        ∫ initial in (branches index).source, ‖f initial‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using
      (integrable_and_integral_abs_tsum_partialEquivSourceFiber_of_measurePreserving
        (branches index) (data index) (forward index) (inverse index) f hf.integrableOn).2
  have sourceSum := hasSum_integral_iUnion sourcesMeasurable disjoint hf.integrableOn
  have normSourceSum := hasSum_integral_iUnion sourcesMeasurable disjoint hf.norm.integrableOn
  have normIntegralSummable : Summable (fun index => ∫ output, ‖terms index output‖ ∂ν) :=
    normSourceSum.summable.congr (fun index => (normIntegral index).symm)
  have signed := ae_summable_norm_and_integrable_tsum_of_integral_norm
    ν terms termIntegrable normIntegralSummable
  have norms := ae_summable_norm_and_integrable_tsum_of_integral_norm
    ν (fun index output => ‖terms index output‖) (fun index => (termIntegrable index).norm)
    (by simpa only [norm_norm] using normIntegralSummable)
  refine ⟨signed.1, signed.2.1, ?_, norms.2.1, ?_⟩
  · calc
      (∫ output, ∑' index, terms index output ∂ν) =
          ∑' index, ∫ output, terms index output ∂ν := signed.2.2
      _ = ∑' index, ∫ initial in (branches index).source, f initial ∂μ :=
        tsum_congr termIntegral
      _ = ∫ initial in ⋃ index, (branches index).source, f initial ∂μ := sourceSum.tsum_eq
      _ = ∫ initial, f initial ∂μ := fullIntegral f
  · calc
      (∫ output, ∑' index, ‖terms index output‖ ∂ν) =
          ∑' index, ∫ output, ‖terms index output‖ ∂ν := norms.2.2
      _ = ∑' index, ∫ initial in (branches index).source, ‖f initial‖ ∂μ :=
        tsum_congr normIntegral
      _ = ∫ initial in ⋃ index, (branches index).source, ‖f initial‖ ∂μ := normSourceSum.tsum_eq
      _ = ∫ initial, ‖f initial‖ ∂μ := fullIntegral (fun initial => ‖f initial‖)

end

end Boltzmann.Molecule
