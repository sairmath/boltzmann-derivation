module

public import Boltzmann.HardSphere.ExtendedPhysicalRelabelFlow
public import Boltzmann.HardSphere.ExtendedPhysicalRelabelMeasure
public import Boltzmann.HardSphere.ExtendedPhysicalRelabelRawFiber

/-!
# Physical permutation covariance of original E-fiber transport

At each fixed query, one output full-volume set works for every physical
permutation and every real density. Its construction uses the established
forward null-image law for E and for both physical relabelings. Thus AE
flow covariance is upgraded to actual equivalence of the literal raw
fibers, with each original initial point relabeled exactly. Input-side
AE equality alone is never used to identify raw sums.

The sum identities concern literal real series, with no convergence claim
for arbitrary densities. Actual summability is separately transported by
the same equivalence. An AE symmetric density consequently has AE symmetric
E transport, after the forward image of its original disagreement set is
also discarded. Every output-null statement is for a fixed query, including
zero; no common output exceptional set over all queries is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Set
open scoped NNReal

noncomputable section

/-- For each fixed query, ONE output AE set supports original-fiber
equivalences for ALL physical permutations. The original initial point
is exactly relabeled forward and by the inverse permutation backward. -/
theorem ae_allPermutations_extendedAE_rawFiber_equiv_physicalRelabel
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) :
    ∀ᵐ output ∂volume, ∀ permutation : Equiv.Perm (Fin N), ∃ equiv :
      {initial // input.extendedAERealization.flowMap query initial = output} ≃
        {initial // input.extendedAERealization.flowMap query initial =
          relabelConfiguration permutation output},
      (∀ initial, (equiv initial).1 = relabelConfiguration permutation initial.1) ∧
        (∀ initial, (equiv.symm initial).1 =
          relabelConfiguration permutation.symm initial.1) := by
  rw [ae_all_iff]
  intro permutation
  let relabel : Configuration d N ≃ Configuration d N :=
    { toFun := relabelConfiguration permutation
      invFun := relabelConfiguration permutation.symm
      left_inv := relabelConfiguration_symm permutation
      right_inv := fun initial => by
        simpa only [Equiv.symm_symm] using
          relabelConfiguration_symm permutation.symm initial }
  exact ae_rawFiber_equiv_of_ae_conjugacy volume
    (input.extendedAERealization.flowMap query) relabel
    (input.ae_allPermutations_allTimes_extendedAEFlowMap_physicalRelabel.mono
      (fun _ agrees => agrees permutation query))
    (input.volume_extendedAEFlowMap_image_eq_zero_physicalLabels query)
    (volume_relabelConfiguration_image_eq_zero permutation)
    (volume_relabelConfiguration_image_eq_zero permutation.symm)

/-- E raw transport conjugates physical relabeling at a fixed query,
uniformly over every permutation and every original-input real density.
No summability is silently inferred for arbitrary real densities. -/
theorem ae_allPermutations_extendedAE_rawFiber_transfer_physicalRelabel
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) :
    ∀ᵐ output ∂volume, ∀ permutation : Equiv.Perm (Fin N),
      ∀ density : Configuration d N → ℝ,
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial =
          relabelConfiguration permutation output}, density initial.1) =
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          density (relabelConfiguration permutation initial.1) := by
  filter_upwards [input.ae_allPermutations_extendedAE_rawFiber_equiv_physicalRelabel query]
    with output allFibers
  intro permutation density
  obtain ⟨equiv, forward, _inverse⟩ := allFibers permutation
  calc
    (∑' initial : {initial // input.extendedAERealization.flowMap query initial =
        relabelConfiguration permutation output}, density initial.1) =
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          density (equiv initial).1 :=
      (equiv.tsum_eq (fun initial => density initial.1)).symm
    _ = ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          density (relabelConfiguration permutation initial.1) :=
      tsum_congr (fun initial => congrArg density (forward initial))

/-- The original-point equivalence also transports actual summability
of the two real series, independently of their totalized sum identity. -/
theorem ae_allPermutations_extendedAE_rawFiber_summable_physicalRelabel
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) :
    ∀ᵐ output ∂volume, ∀ permutation : Equiv.Perm (Fin N),
      ∀ density : Configuration d N → ℝ,
      Summable (fun initial : {initial // input.extendedAERealization.flowMap query initial =
          relabelConfiguration permutation output} => density initial.1) ↔
        Summable (fun initial :
          {initial // input.extendedAERealization.flowMap query initial = output} =>
          density (relabelConfiguration permutation initial.1)) := by
  filter_upwards [input.ae_allPermutations_extendedAE_rawFiber_equiv_physicalRelabel query]
    with output allFibers
  intro permutation density
  obtain ⟨equiv, forward, _inverse⟩ := allFibers permutation
  have values : (fun initial => density (equiv initial).1) =
      (fun initial => density (relabelConfiguration permutation initial.1)) :=
    funext (fun initial => congrArg density (forward initial))
  simpa only [Function.comp_def, values] using
    (equiv.summable_iff (f := fun initial => density initial.1)).symm

/-- An AE physically symmetric real density has AE physically symmetric
raw E transport. The proof discards the actual forward null image of
its input disagreement set, so every original preimage is controlled. -/
theorem ae_allPermutations_extendedAE_rawFiber_transfer_of_ae_symmetric
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (query : ℝ≥0) (density : Configuration d N → ℝ)
    (symmetric : ∀ᵐ initial ∂volume, ∀ permutation : Equiv.Perm (Fin N),
      density (relabelConfiguration permutation initial) = density initial) :
    ∀ᵐ output ∂volume, ∀ permutation : Equiv.Perm (Fin N),
      (∑' initial : {initial // input.extendedAERealization.flowMap query initial =
          relabelConfiguration permutation output}, density initial.1) =
        ∑' initial : {initial // input.extendedAERealization.flowMap query initial = output},
          density initial.1 := by
  let disagreement : Set (Configuration d N) := {initial |
    ¬ ∀ permutation : Equiv.Perm (Fin N),
      density (relabelConfiguration permutation initial) = density initial}
  have null : volume disagreement = 0 := ae_iff.mp symmetric
  have imageNull := input.volume_extendedAEFlowMap_image_eq_zero_physicalLabels
    query disagreement null
  filter_upwards [input.ae_allPermutations_extendedAE_rawFiber_transfer_physicalRelabel query,
    measure_eq_zero_iff_ae_notMem.mp imageNull] with output conjugacy outside
  intro permutation
  rw [conjugacy permutation density]
  apply tsum_congr
  intro initial
  have agrees : ∀ permutation : Equiv.Perm (Fin N),
      density (relabelConfiguration permutation initial.1) = density initial.1 := by
    by_contra different
    exact outside ⟨initial.1, different, initial.property⟩
  exact agrees permutation

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
