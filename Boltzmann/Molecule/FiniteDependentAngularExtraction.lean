module

public import Boltzmann.Molecule.Definition818FiniteDependentUpdateIntegral

/-!
# Independent angular integration through the actual finite update recursion

This is the finite Tonelli step in the explanation following (9.66),
locked paper printed page 88. The SAME complete continuation is retained.
Only an independent angular integration is moved outside the existing
orderedUpdateIntegral; no state-dependent local operator is permuted.
Each local kernel still sees the entire current tuple, including all
earlier updates and copied anchors. Repeated coordinates and empty lists
remain admissible, and zero or infinite masses are not normalized away.

The existing chronologicalKernel representation proves the finite
iteration internally. Joint continuation measurability is obtained by
retaining the fresh angular parameter while projecting ONLY that parameter
away from the same chronological kernel's input.

This analytic bridge is intended for selected normal components separated
by unselected native updates. It does not identify arbitrary terminal
contact kernels with the original source or prove full (9.66) by itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteDependentAngularExtraction

open MeasureTheory ProbabilityTheory
open FiniteDependentUpdateIntegral
open scoped ENNReal

noncomputable section

variable {B : Type*} [MeasurableSpace B]
  {ι : Type*} [DecidableEq ι] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]
  {Theta : Type*} [MeasurableSpace Theta]

variable (localKernel : (i : ι) → Kernel (B × ((i : ι) → X i)) (X i))
  [∀ i, IsSFiniteKernel (localKernel i)]

/-- The fresh angular parameter is retained in the continuation, while
the exact original finite kernel still depends on the complete CURRENT
state. No separate continuation-measurability premise is introduced. -/
theorem measurable_orderedUpdateIntegral_parameter
    (order : List ι) {H : Theta × (B × ((i : ι) → X i)) → ℝ≥0∞} (hH : Measurable H) :
    Measurable (fun input : Theta × (B × ((i : ι) → X i)) =>
      orderedUpdateIntegral localKernel order
        (fun state => H (input.1, state)) input.2) := by
  let lifted : Kernel (Theta × (B × ((i : ι) → X i))) (B × ((i : ι) → X i)) :=
    (chronologicalKernel localKernel order).comap
      (Prod.snd : Theta × (B × ((i : ι) → X i)) → (B × ((i : ι) → X i))) measurable_snd
  letI : IsSFiniteKernel lifted := by
    dsimp only [lifted]
    infer_instance
  have hPair : Measurable
      (fun pair : (Theta × (B × ((i : ι) → X i))) × (B × ((i : ι) → X i)) => H (pair.1.1, pair.2)) :=
    hH.comp (measurable_fst.fst.prodMk measurable_snd)
  have hIntegral : Measurable (fun input : Theta × (B × ((i : ι) → X i)) =>
      ∫⁻ state, H (input.1, state)
        ∂chronologicalKernel localKernel order input.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := lifted) hPair
  have same :
      (fun input : Theta × (B × ((i : ι) → X i)) =>
        ∫⁻ state, H (input.1, state)
          ∂chronologicalKernel localKernel order input.2) =
      (fun input : Theta × (B × ((i : ι) → X i)) =>
        orderedUpdateIntegral localKernel order
          (fun state => H (input.1, state)) input.2) := by
    funext input
    exact lintegral_chronologicalKernel localKernel order
      (hH.comp (measurable_const.prodMk measurable_id)) input.2
  rw [← same]
  exact hIntegral

/-- Move an independent s-finite angular integral outside ANY supplied
finite update order. The ordered state-dependent kernels, complete Q,
and every deterministic coordinate update remain literally unchanged.
This uses no integrability, independence of the kernels from the current
state, unit mass, finiteness of mass, or nonempty-carrier assumption. -/
theorem orderedUpdateIntegral_lintegral
    (order : List ι) (nu : Measure Theta) [SFinite nu]
    {H : Theta × (B × ((i : ι) → X i)) → ℝ≥0∞} (hH : Measurable H) (input : (B × ((i : ι) → X i))) :
    orderedUpdateIntegral localKernel order
        (fun state => ∫⁻ theta, H (theta, state) ∂nu) input =
      ∫⁻ theta, orderedUpdateIntegral localKernel order
        (fun state => H (theta, state)) input ∂nu := by
  have hIntegrated : Measurable (fun state : (B × ((i : ι) → X i)) =>
      ∫⁻ theta, H (theta, state) ∂nu) :=
    hH.lintegral_prod_left'
  have hSwapped : Measurable (fun pair : (B × ((i : ι) → X i)) × Theta => H (pair.2, pair.1)) :=
    hH.comp measurable_swap
  calc
    _ = ∫⁻ state, ∫⁻ theta, H (theta, state) ∂nu
        ∂chronologicalKernel localKernel order input :=
      (lintegral_chronologicalKernel localKernel order hIntegrated input).symm
    _ = ∫⁻ theta, ∫⁻ state, H (theta, state)
        ∂chronologicalKernel localKernel order input ∂nu :=
      lintegral_lintegral_swap hSwapped.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro theta
      exact lintegral_chronologicalKernel localKernel order
        (hH.comp (measurable_const.prodMk measurable_id)) input

end

end Boltzmann.Molecule.FiniteDependentAngularExtraction
