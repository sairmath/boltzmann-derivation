module

public import Boltzmann.HardSphere.AlexanderTruncatedMeasuredPartition
public import Boltzmann.HardSphere.AlexanderModifiedNullImages
public import Boltzmann.HardSphere.AlexanderSignedPartitionIntegration

/-!
# The actual concrete truncated signed all-preimage integral theorem

For the computed particle-count history rule, the SAME actual raw flow has
proved physical source branches, a measurable conull partition, finite fibers
and null images. The signed all-preimage operator is therefore integrable
and preserves the integral. Overlapping target images retain multiplicity.

This supplies the history-dependent analytic step in Alexander.tex (4).
Identification of the computed particle graph with the source layered
C-molecule and its prescribed-history constraints remains separate; no
equality with the different printed atom-count gate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- Every integrable real function has an integrable signed all-preimage
sum under the actual concrete truncated flow, with the same total integral
on FULL Euclidean configuration space. Dimension, diameter, truncation
threshold and time remain explicit; no branch or summability premise occurs. -/
theorem integrable_integral_alexanderTruncatedHistoryFlowOperatorReal
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) (T : ℝ≥0)
    (f : Boltzmann.Configuration d N → ℝ) (integrable : Integrable f volume) :
    Integrable ((alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).flowOperatorReal T f) volume ∧
      (∫ W, (alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).flowOperatorReal T f W ∂volume) =
        ∫ Z, f Z ∂volume := by
  letI := configurationVolume_isAddHaarMeasure d N
  obtain ⟨sources, measurable, disjoint, cover, branches⟩ :=
    exists_measurable_partition_alexanderTruncatedHistoryFlow (N := N) (Γ := Γ) hd hε hΛ T
  choose L derivative injective unitJacobian using branches
  exact integrable_integral_phaseFiberSumReal_of_countable_partition volume
    ((alexanderTruncatedHistoryRegularRealization hd hε Λ Γ).flowMap T)
    (finite_fiber_alexanderModifiedFlow hd hε (alexanderTruncatedHistoryGoverningProperty Λ Γ) T)
    (fun {bad} null => volume_image_alexanderModifiedFlow_of_null hd hε
      (alexanderTruncatedHistoryGoverningProperty Λ Γ) T (bad := bad) null)
    sources measurable disjoint cover L derivative injective unitJacobian f integrable

end Boltzmann.HardSphere
