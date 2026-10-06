module

public import Boltzmann.HardSphere.Section5GeometricSourceAEPropagation

/-!
# Integration through the original supported geometric raw fiber

Only the already proved finiteness of the supported physical fiber and
physical null-image theorem are used. Integrability is required of actual
input sections, not an asserted operator equality. No selected-flow
measurability, reverse support, or replay/geometric identification is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricNestedIntegral
open Classical Boltzmann.Molecule MeasureTheory Set
open Definition322323GeometricDynamicsIntegral
open scoped NNReal BigOperators
noncomputable section

variable {data : MoleculeData} (deleted : AllODeletedCMolecule data)
  (labels : NormalizedLineLabeling data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)
  {A : Type*} [MeasurableSpace A] (measure : Measure A)
  (kernel : Configuration d data.incidence.lineCount → A → ℝ)

/-- Integration commutes with the genuine supported geometric fiber at
an output where every supported input section is integrable. The support
and all physical preimages remain the original ones. -/
theorem geometricUnsignedOperator_integral
    (output : Configuration d data.incidence.lineCount)
    (sections : ∀ initial,
      geometricAllOTrajectory deleted labels hd positive tau initial
        (associatedTransportTime data tau.1) = output →
      initial ∈ geometricReductionSupport deleted labels hd positive tau →
      Integrable (kernel initial) measure) :
    geometricUnsignedOperator deleted labels hd positive tau
      (fun initial => ∫ parameter, kernel initial parameter ∂measure) output =
      ∫ parameter, geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => kernel initial parameter) output ∂measure := by
  let Fiber := {initial // geometricAllOTrajectory deleted labels hd positive tau initial
    (associatedTransportTime data tau.1) = output}
  let supported : Set Fiber := {initial | initial.1 ∈ geometricReductionSupport deleted labels hd positive tau}
  have finite : supported.Finite := by
    apply Set.Finite.of_injOn (f := fun initial : Fiber => initial.1) ?_
      Subtype.val_injective.injOn (finite_geometricSupportedFiber deleted labels hd positive tau output)
    intro initial member
    exact ⟨initial.2, member⟩
  let indices := finite.toFinset
  have formula (density : Configuration d data.incidence.lineCount → ℝ) :
      geometricUnsignedOperator deleted labels hd positive tau density output =
        ∑ initial ∈ indices,
          (geometricReductionSupport deleted labels hd positive tau).indicator density initial.1 := by
    apply tsum_eq_sum
    intro initial absent
    apply indicator_of_notMem
    intro member
    exact absent (finite.mem_toFinset.mpr member)
  have integrable (initial : Fiber) (member : initial ∈ indices) :
      Integrable (fun parameter =>
        (geometricReductionSupport deleted labels hd positive tau).indicator
          (fun phases => kernel phases parameter) initial.1) measure := by
    have inside : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau :=
      finite.mem_toFinset.mp member
    simp only [indicator_of_mem inside]
    exact sections initial.1 initial.2 inside
  simp_rw [formula]
  rw [integral_finsetSum indices integrable]
  apply Finset.sum_congr rfl
  intro initial member
  have inside : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau :=
      finite.mem_toFinset.mp member
  simp only [indicator_of_mem inside]

/-- Actual AE input-section integrability suffices on ONE output conull
set. Every supported preimage of a bad input is excluded by the existing
physical-query null-image theorem, including exceptional selected inputs. -/
theorem ae_geometricUnsignedOperator_integral
    (sections : ∀ᵐ initial ∂volume, Integrable (kernel initial) measure) :
    ∀ᵐ output ∂volume,
      geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => ∫ parameter, kernel initial parameter ∂measure) output =
        ∫ parameter, geometricUnsignedOperator deleted labels hd positive tau
          (fun initial => kernel initial parameter) output ∂measure := by
  have badNull : volume {initial | ¬ Integrable (kernel initial) measure} = 0 :=
    ae_iff.mp sections
  have imageNull := volume_associatedReduction_physicalQuery_image_eq_zero
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
    (associatedTransportTime data tau.1) ⟨zero_le, le_rfl⟩
    {initial | ¬ Integrable (kernel initial) measure} badNull
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  apply geometricUnsignedOperator_integral deleted labels hd positive tau measure kernel output
  intro initial endpoint supported
  by_contra bad
  obtain ⟨actual, _named⟩ := supported
  apply outside
  refine ⟨geometricAllOTrajectory deleted labels hd positive tau initial, actual, ?_, endpoint.symm⟩
  rw [geometricAllOTrajectory_zero]
  exact bad

end
end Boltzmann.HardSphere.Section5GeometricNestedIntegral
