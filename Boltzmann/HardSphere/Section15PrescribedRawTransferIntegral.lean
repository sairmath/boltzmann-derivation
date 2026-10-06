module

public import Boltzmann.HardSphere.Section15PrescribedFlowMeasurable
public import Boltzmann.HardSphere.ModifiedAEConditionalRawTransferIntegral

/-!
# The actual prescribed raw-fiber transfer has the existing integral laws

Supply the generic modified-transfer theorem with the proved finite
canonical selection and the newly proved actual flow AE measurability.
Its existing partition and forward null-image arguments apply directly
to the SAME original identity-fallback map and literal physical fibers.
No branch-series, Liouville, convergence or integral law is proved again.

Signed and absolute-density integrals are preserved; the signed transfer
is L1-contractive. This does not identify geometric molecular support,
prove the original Proposition-7.5 formula or assert an error smallness
factor. Arbitrary exceptional fallbacks are not substituted into raw fibers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
  (labels : NormalizedLineLabeling data.incidence)

include wf

/-- The original prescribed raw output fiber has AE absolute convergence,
true integrability, and the exact signed and absolute-density integrals.
Finite-history and map-measurability inputs are both already proved. -/
theorem section15_prescribed_rawFiber_transfer_integrable_and_integral
    (query : ℝ≥0) (f : Configuration d data.incidence.lineCount → ℝ) (integrable : Integrable f) :
    let selection := alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // selection.flowMap query initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // selection.flowMap query initial = output}, f initial.1) ∧
      (∫ output, ∑' initial : {initial // selection.flowMap query initial = output}, f initial.1) =
        ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // selection.flowMap query initial = output}, |f initial.1|) ∧
      (∫ output, ∑' initial : {initial // selection.flowMap query initial = output}, |f initial.1|) =
        ∫ initial, |f initial| :=
  (alexanderFiniteCanonicalSelection dimension positive
    (section15PrescribedHistoryGoverning labels)).rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
      (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive query
      (fun initial outside => alexanderFiniteCanonicalSelection_finite dimension positive
        (section15PrescribedHistoryGoverning labels) initial outside query)
      (aemeasurable_section15PrescribedFlowMap wf dimension positive labels query) f integrable

/-- The signed literal raw transfer is L1-contractive, by the existing
absolute-density argument; no signed isometry or small error gain is claimed. -/
theorem section15_integral_abs_prescribed_rawFiber_transfer_le
    (query : ℝ≥0) (f : Configuration d data.incidence.lineCount → ℝ) (integrable : Integrable f) :
    let selection := alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)
    (∫ output, |∑' initial : {initial // selection.flowMap query initial = output}, f initial.1|) ≤
      ∫ initial, |f initial| :=
  (alexanderFiniteCanonicalSelection dimension positive
    (section15PrescribedHistoryGoverning labels)).integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
      (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive query
      (fun initial outside => alexanderFiniteCanonicalSelection_finite dimension positive
        (section15PrescribedHistoryGoverning labels) initial outside query)
      (aemeasurable_section15PrescribedFlowMap wf dimension positive labels query) f integrable

end
end Boltzmann.HardSphere
