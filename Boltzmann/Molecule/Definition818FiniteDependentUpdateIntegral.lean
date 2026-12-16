module

public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Finite chronological integration of dependent coordinate updates

Supporting lemmas for the ordered cut execution in Definition 8.16.
Every local kernel sees the SAME external parameter and entire CURRENT
dependent tuple. A step samples only its own coordinate, keeps that external
parameter unchanged and deterministically updates the incoming tuple.
The first coordinate of a list is integrated outermost; append is
block composition in that order. No independence, permutation, Markov,
unit-mass or probability premise is used. Repeated coordinates are allowed.
This generic lemma does not assert any physical source or cut identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteDependentUpdateIntegral

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {B : Type*} [MeasurableSpace B]
    {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (localKernel : (i : ι) → Kernel (B × ((j : ι) → X j)) (X i))

/-- Keep the external parameter literally unchanged while updating exactly
one coordinate of the actual incoming dependent tuple. -/
def coordinateUpdate (i : ι) (input : B × ((j : ι) → X j)) (value : X i) :
    B × ((j : ι) → X j) :=
  (input.1, Function.update input.2 i value)

/-- Joint measurability includes the retained external parameter. -/
theorem measurable_coordinateUpdate (i : ι) :
    Measurable (fun input : (B × ((j : ι) → X j)) × X i =>
      coordinateUpdate i input.1 input.2) :=
  measurable_fst.fst.prodMk
    (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd))

omit [MeasurableSpace B] [∀ i, MeasurableSpace (X i)] in
/-- Every step retains the original external parameter pointwise. -/
theorem coordinateUpdate_fst (i : ι) (input : B × ((j : ι) → X j))
    (value : X i) : (coordinateUpdate i input value).1 = input.1 := rfl

/-- Sample one coordinate at the current full tuple, retaining every other
coordinate by the literal dependent `Function.update`. -/
def updateKernel (i : ι) :
    Kernel (B × ((j : ι) → X j)) (B × ((j : ι) → X j)) :=
  ((Kernel.id : Kernel (B × ((j : ι) → X j)) (B × ((j : ι) → X j))).prod
    (localKernel i)).map (fun input => coordinateUpdate i input.1 input.2)

instance instIsSFiniteKernelUpdateKernel (i : ι)
    [IsSFiniteKernel (localKernel i)] : IsSFiniteKernel (updateKernel localKernel i) := by
  unfold updateKernel
  infer_instance

/-- Exact one-step SAME joint integrand, with the local law evaluated at
the incoming tuple and no loss or renormalization of its mass. -/
theorem lintegral_updateKernel (i : ι) [IsSFiniteKernel (localKernel i)]
    {Q : (B × ((j : ι) → X j)) → ℝ≥0∞} (measurableQ : Measurable Q)
    (input : B × ((j : ι) → X j)) :
    (∫⁻ output, Q output ∂updateKernel localKernel i input) =
      ∫⁻ value, Q (input.1, Function.update input.2 i value) ∂localKernel i input := by
  unfold updateKernel
  rw [Kernel.lintegral_map _ (measurable_coordinateUpdate i) input measurableQ]
  exact Kernel.lintegral_id_prod (measurableQ.comp (measurable_coordinateUpdate i))
    (localKernel i) input

/-- Even nonunit or infinite local mass is retained by a coordinate step. -/
theorem updateKernel_apply_univ (i : ι) [IsSFiniteKernel (localKernel i)]
    (input : B × ((j : ι) → X j)) :
    updateKernel localKernel i input Set.univ = localKernel i input Set.univ := by
  simpa only [lintegral_one] using
    lintegral_updateKernel localKernel i (Q := fun _ => 1) measurable_const input

/-- Chronological list execution: the first update supplies the incoming
tuple for all later updates. The empty list is the identity kernel. -/
def chronologicalKernel
    (localKernel : (i : ι) → Kernel (B × ((j : ι) → X j)) (X i)) : List ι →
    Kernel (B × ((j : ι) → X j)) (B × ((j : ι) → X j))
  | [] => Kernel.id
  | i :: rest => (chronologicalKernel localKernel rest).comp (updateKernel localKernel i)

/-- Empty execution is exactly the identity, not a unit-mass assumption
on any of the local kernels. -/
theorem chronologicalKernel_nil : chronologicalKernel localKernel [] = Kernel.id := rfl

instance instIsSFiniteKernelChronologicalKernel
    [∀ i, IsSFiniteKernel (localKernel i)] (order : List ι) :
    IsSFiniteKernel (chronologicalKernel localKernel order) := by
  induction order with
  | nil =>
      change IsSFiniteKernel
        (Kernel.id : Kernel (B × ((j : ι) → X j)) (B × ((j : ι) → X j)))
      infer_instance
  | cons i rest ih =>
      letI := ih
      change IsSFiniteKernel
        ((chronologicalKernel localKernel rest).comp (updateKernel localKernel i))
      infer_instance

/-- Literal iterated lower integral; no preconstructed kernel is used in
this definition. The head coordinate is explicitly outermost. -/
def orderedUpdateIntegral
    (localKernel : (i : ι) → Kernel (B × ((j : ι) → X j)) (X i)) :
    List ι → ((B × ((j : ι) → X j)) → ℝ≥0∞) →
    (B × ((j : ι) → X j)) → ℝ≥0∞
  | [], Q => Q
  | i :: rest, Q => fun input =>
      ∫⁻ value, orderedUpdateIntegral localKernel rest Q (coordinateUpdate i input value)
        ∂localKernel i input

/-- Empty execution retains the complete test function and incoming state. -/
theorem orderedUpdateIntegral_nil
    (Q : (B × ((j : ι) → X j)) → ℝ≥0∞) (input : B × ((j : ι) → X j)) :
    orderedUpdateIntegral localKernel [] Q input = Q input := rfl

/-- Joint continuation measurability is derived from the local s-finite
kernels and measurable update, rather than added as an execution premise. -/
theorem measurable_orderedUpdateIntegral [∀ i, IsSFiniteKernel (localKernel i)]
    (order : List ι) {Q : (B × ((j : ι) → X j)) → ℝ≥0∞}
    (measurableQ : Measurable Q) :
    Measurable (orderedUpdateIntegral localKernel order Q) := by
  induction order with
  | nil => exact measurableQ
  | cons i rest ih =>
      change Measurable (fun input =>
        ∫⁻ value, orderedUpdateIntegral localKernel rest Q
          (coordinateUpdate i input value) ∂localKernel i input)
      exact Measurable.lintegral_kernel_prod_right' (κ := localKernel i)
        (ih.comp (measurable_coordinateUpdate i))

/-- Identification of chronological kernel execution with the directly
defined nested integral, retaining the SAME full joint integrand. -/
theorem lintegral_chronologicalKernel [∀ i, IsSFiniteKernel (localKernel i)]
    (order : List ι) {Q : (B × ((j : ι) → X j)) → ℝ≥0∞}
    (measurableQ : Measurable Q) (input : B × ((j : ι) → X j)) :
    (∫⁻ output, Q output ∂chronologicalKernel localKernel order input) =
      orderedUpdateIntegral localKernel order Q input := by
  induction order generalizing input with
  | nil => exact Kernel.lintegral_id' measurableQ input
  | cons i rest ih =>
      change (∫⁻ output, Q output
        ∂((chronologicalKernel localKernel rest).comp (updateKernel localKernel i)) input) =
          ∫⁻ value, orderedUpdateIntegral localKernel rest Q
            (coordinateUpdate i input value) ∂localKernel i input
      rw [Kernel.lintegral_comp _ _ _ measurableQ]
      rw [lintegral_updateKernel localKernel i
        (measurableQ.lintegral_kernel (κ := chronologicalKernel localKernel rest)) input]
      exact lintegral_congr fun value => ih (coordinateUpdate i input value)

/-- Append does not swap dependent steps: the first block supplies the
actual whole tuple at which the later block is started. -/
theorem chronologicalKernel_append (first later : List ι) :
    chronologicalKernel localKernel (first ++ later) =
      (chronologicalKernel localKernel later).comp
        (chronologicalKernel localKernel first) := by
  induction first with
  | nil => simp only [List.nil_append, chronologicalKernel, Kernel.comp_id]
  | cons i rest ih =>
      simp only [List.cons_append, chronologicalKernel, ih, Kernel.comp_assoc]

/-- The same block law holds for the direct nested integrals without
discarding mass and without any independence or permutation assertion. -/
theorem orderedUpdateIntegral_append (first later : List ι)
    (Q : (B × ((j : ι) → X j)) → ℝ≥0∞) (input : B × ((j : ι) → X j)) :
    orderedUpdateIntegral localKernel (first ++ later) Q input =
      orderedUpdateIntegral localKernel first
        (orderedUpdateIntegral localKernel later Q) input := by
  induction first generalizing input with
  | nil => rfl
  | cons i rest ih =>
      change (∫⁻ value, orderedUpdateIntegral localKernel (rest ++ later) Q
        (coordinateUpdate i input value) ∂localKernel i input) =
          ∫⁻ value, orderedUpdateIntegral localKernel rest
            (orderedUpdateIntegral localKernel later Q)
            (coordinateUpdate i input value) ∂localKernel i input
      exact lintegral_congr fun value => ih (coordinateUpdate i input value)

/-- Explicit mass bookkeeping across blocks; the later mass is evaluated
at the actual output of the first block, and need not be one or constant. -/
theorem chronologicalKernel_append_apply_univ (first later : List ι)
    (input : B × ((j : ι) → X j)) :
    chronologicalKernel localKernel (first ++ later) input Set.univ =
      ∫⁻ intermediate, chronologicalKernel localKernel later intermediate Set.univ
        ∂chronologicalKernel localKernel first input := by
  rw [chronologicalKernel_append]
  exact Kernel.comp_apply' _ _ _ MeasurableSet.univ

end

end Boltzmann.Molecule.FiniteDependentUpdateIntegral
