module

public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Definition 7.3: domination under an actual product-coordinate update

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed
page 64. This is a generic measure-theoretic helper for a local pair update;
it does not identify an actual molecule's live-coordinate chart or input law.

A kernel from `P` to `P × T` supplies a new pair and an auxiliary time.
The constructed kernel on `P × R` literally discards that output time and
retains the input's entire complement `R`. Its fibers are mapped original
kernel measures, including the original zero fibers. Genuine s-finiteness
of the local kernel proves measurability through the parallel-product API;
the definition is not a zero fallback for a missing measure-class instance.

Only the reference measure is a product. Its exact image is the outgoing
pair marginal times the untouched complement measure. Domination of this
pair marginal therefore gives joint domination, including for any input
measure below the reference product. That arbitrary input need not factor
and has no s-finiteness, finite-mass, probability or Markov hypothesis.
No actual prefix-input domination, physical event or time-nullity result
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {P R T : Type*} [MeasurableSpace P] [MeasurableSpace R] [MeasurableSpace T]

private theorem productUpdate_parallel_apply
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ] (input : P × R) :
    ((κ.map Prod.fst) ∥ₖ (Kernel.id : Kernel R R)) input =
      (κ input.1).map (fun output => (output.1, input.2)) := by
  rw [Kernel.parallelComp_apply, Kernel.map_apply _ measurable_fst,
    Kernel.id_apply, Measure.prod_dirac]
  exact Measure.map_map measurable_prodMk_right measurable_fst

/-- The literal local-pair update, preserving the whole complement and
forgetting only the local kernel's auxiliary output time. -/
def definition73ProductUpdateKernel
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ] : Kernel (P × R) (P × R) where
  toFun input := (κ input.1).map (fun output => (output.1, input.2))
  measurable' := by
    have equal :
        (fun input : P × R =>
          (κ input.1).map (fun output => (output.1, input.2))) =
        ((κ.map Prod.fst) ∥ₖ (Kernel.id : Kernel R R)) := by
      funext input
      exact (productUpdate_parallel_apply κ input).symm
    rw [equal]
    exact Kernel.measurable _

/-- Exact original-kernel fiber; no factorization of the input is involved. -/
theorem definition73ProductUpdateKernel_apply
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ] (input : P × R) :
    definition73ProductUpdateKernel κ input =
      (κ input.1).map (fun output => (output.1, input.2)) := rfl

private theorem productUpdate_eq_parallel
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ] :
    definition73ProductUpdateKernel (R := R) κ =
      (κ.map Prod.fst) ∥ₖ (Kernel.id : Kernel R R) := by
  apply DFunLike.ext
  intro input
  exact (productUpdate_parallel_apply κ input).symm

/-- S-finiteness of the actual update is derived from the actual local kernel. -/
theorem isSFiniteKernel_definition73ProductUpdateKernel
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ] :
    IsSFiniteKernel (definition73ProductUpdateKernel (R := R) κ) := by
  rw [productUpdate_eq_parallel]
  infer_instance

/-- Exact reference-product image: only the pair marginal changes. -/
theorem definition73ProductUpdateKernel_comp_prod
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ]
    (μ : Measure P) (ν : Measure R) [SFinite μ] [SFinite ν] :
    definition73ProductUpdateKernel κ ∘ₘ (μ.prod ν) =
      ((κ ∘ₘ μ).map Prod.fst).prod ν := by
  rw [productUpdate_eq_parallel, Measure.map_comp μ κ measurable_fst]
  exact Measure.prod_comp_left.symm

/-- Pair-marginal domination gives domination of the actual reference-product
update, with no normalization or finite-total-mass hypothesis. -/
theorem definition73ProductUpdateKernel_comp_prod_le
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ]
    (μ : Measure P) (ν : Measure R) [SFinite μ] [SFinite ν]
    (outgoing : (κ ∘ₘ μ).map Prod.fst ≤ μ) :
    definition73ProductUpdateKernel κ ∘ₘ (μ.prod ν) ≤ μ.prod ν := by
  rw [definition73ProductUpdateKernel_comp_prod]
  exact Measure.prod_mono outgoing le_rfl

/-- The same domination holds for any input below the reference product.
The input is not assumed independent, s-finite, finite or normalized. -/
theorem definition73ProductUpdateKernel_comp_le_of_le_prod
    (κ : Kernel P (P × T)) [IsSFiniteKernel κ]
    (μ : Measure P) (ν : Measure R) [SFinite μ] [SFinite ν]
    (outgoing : (κ ∘ₘ μ).map Prod.fst ≤ μ)
    (ξ : Measure (P × R)) (input_le : ξ ≤ μ.prod ν) :
    definition73ProductUpdateKernel κ ∘ₘ ξ ≤ μ.prod ν := by
  refine le_trans ?_
    (definition73ProductUpdateKernel_comp_prod_le κ μ ν outgoing)
  apply Measure.le_iff.2
  intro s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_mono' input_le le_rfl

end

end Boltzmann.Molecule
