module

public import Boltzmann.HardSphere.ModifiedDynamicsAERealization
public import Boltzmann.Molecule.BareExtendedFiniteHistoryNullImage

/-!
# Selection independence of guarded E-realizations and their raw sums

Locked source: arXiv:2408.07818v3, Remark 3.16, equation (3.4)
and Appendix A (A.1)--(A.2), printed pages 30 and 187.
Almost-everywhere uniqueness first identifies any two guarded selections
on ONE initial AE set before ALL queries. Equality of the raw fiber sums
does NOT follow from that input-AE equality alone: both actual forward
null-image laws are used to discard the images of its disagreement set.

Outside those images, the two raw fibers are genuinely equivalent with
the SAME initial value in both directions. Thus a SINGLE output AE set
works for all original-input real densities, including nonmeasurable ones,
as an equality of literal series. No convergence is claimed for such
arbitrary densities. The E-consumer derives both null-image hypotheses
from the corrected inputs, not from an assumed operator integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open MeasureTheory

noncomputable section

/-- AE uniqueness identifies any two guarded selections before ALL
queries, without constructing any certificate on bad initial states. -/
theorem ae_allTimes_eq_of_wellDefinedAE
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (first second : ModifiedDynamicsAERealization epsilon Pro)
    (wellDefined : ModifiedDynamicsWellDefinedAE epsilon Pro) :
    ∀ᵐ initial : Configuration d N ∂volume, ∀ query : ℝ≥0,
      first.flowMap query initial = second.flowMap query initial := by
  filter_upwards [first.ae_allCertificates_allTimes_eq_of_wellDefinedAE wellDefined,
    measure_eq_zero_iff_ae_notMem.mp second.exceptional_null] with initial agrees outside
  intro query
  exact (agrees (second.certificate initial outside) query).trans
    (second.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) query initial outside).symm

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- Input-AE map equality plus BOTH forward-null image laws yields actual
raw-fiber equivalences on one output AE set. Both readers preserve the
literal original input; summability is not inferred from a sum equality. -/
theorem ae_rawFiber_equiv_of_nullImages
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (first second : α → β)
    (equal : first =ᵐ[μ] second)
    (firstNull : ∀ exceptional : Set α, μ exceptional = 0 → ν (first '' exceptional) = 0)
    (secondNull : ∀ exceptional : Set α, μ exceptional = 0 → ν (second '' exceptional) = 0) :
    ∀ᵐ output ∂ν, ∃ equiv : {initial // first initial = output} ≃
      {initial // second initial = output},
      (∀ initial, (equiv initial).1 = initial.1) ∧
        (∀ initial, (equiv.symm initial).1 = initial.1) := by
  let disagreement : Set α := {initial | first initial ≠ second initial}
  have disagreementNull : μ disagreement = 0 := ae_iff.mp equal
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (firstNull disagreement disagreementNull),
    measure_eq_zero_iff_ae_notMem.mp (secondNull disagreement disagreementNull)]
    with output outsideFirst outsideSecond
  have firstAgree (initial : {initial // first initial = output}) :
      first initial.1 = second initial.1 := by
    by_contra different
    exact outsideFirst ⟨initial.1, different, initial.property⟩
  have secondAgree (initial : {initial // second initial = output}) :
      first initial.1 = second initial.1 := by
    by_contra different
    exact outsideSecond ⟨initial.1, different, initial.property⟩
  let equiv : {initial // first initial = output} ≃
      {initial // second initial = output} :=
    { toFun := fun initial => ⟨initial.1, (firstAgree initial).symm.trans initial.property⟩
      invFun := fun initial => ⟨initial.1, (secondAgree initial).trans initial.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨equiv, fun _ => rfl, fun _ => rfl⟩

/-- Exact original-point fiber equivalence yields equality of literal
sums uniformly in the density, without asserting their convergence. -/
theorem ae_rawFiber_sum_congr_of_nullImages
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (first second : α → β)
    (equal : first =ᵐ[μ] second)
    (firstNull : ∀ exceptional : Set α, μ exceptional = 0 → ν (first '' exceptional) = 0)
    (secondNull : ∀ exceptional : Set α, μ exceptional = 0 → ν (second '' exceptional) = 0) :
    ∀ᵐ output ∂ν, ∀ density : α → ℝ,
      (∑' initial : {initial // first initial = output}, density initial.1) =
        ∑' initial : {initial // second initial = output}, density initial.1 := by
  filter_upwards [ae_rawFiber_equiv_of_nullImages μ ν first second equal firstNull secondNull]
    with output fibers
  obtain ⟨equiv, reader, _inverseReader⟩ := fibers
  intro density
  calc
    (∑' initial : {initial // first initial = output}, density initial.1) =
        ∑' initial : {initial // first initial = output}, density (equiv initial).1 :=
      tsum_congr (fun initial => congrArg density (reader initial).symm)
    _ = ∑' initial : {initial // second initial = output}, density initial.1 :=
      equiv.tsum_eq (fun initial => density initial.1)

/-- The same exact fiber equivalence transfers actual summability, not
just the value of the totalized sum, uniformly in all real densities. -/
theorem ae_rawFiber_summable_congr_of_nullImages
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (first second : α → β)
    (equal : first =ᵐ[μ] second)
    (firstNull : ∀ exceptional : Set α, μ exceptional = 0 → ν (first '' exceptional) = 0)
    (secondNull : ∀ exceptional : Set α, μ exceptional = 0 → ν (second '' exceptional) = 0) :
    ∀ᵐ output ∂ν, ∀ density : α → ℝ,
      Summable (fun initial : {initial // first initial = output} => density initial.1) ↔
        Summable (fun initial : {initial // second initial = output} => density initial.1) := by
  filter_upwards [ae_rawFiber_equiv_of_nullImages μ ν first second equal firstNull secondNull]
    with output fibers
  obtain ⟨equiv, reader, _inverseReader⟩ := fibers
  intro density
  have values : (fun initial : {initial // first initial = output} => density (equiv initial).1) =
      (fun initial : {initial // first initial = output} => density initial.1) :=
    funext (fun initial => congrArg density (reader initial))
  simpa only [Function.comp_def, values] using
    (equiv.summable_iff (f := fun initial => density initial.1))

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory

noncomputable section

/-- Different corrected Alexander selections, even with distinct unused
truncation contexts/readings, have the same E raw-fiber sums almost
everywhere at each fixed query, simultaneously for ALL real densities.
This is an exact carrier bridge, not an assumed selection invariance. -/
theorem ae_extendedAE_rawFiber_sum_selection_independent
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau firstTau : ℝ≥0} {Lambda Gamma firstLambda firstGamma : ℕ}
    {reading firstReading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    {firstContext : Definition43TruncationContext d M.lineCount epsilon firstTau firstLambda firstGamma}
    (first : Proposition45AlexanderAERegularityInput firstReading firstContext)
    (second : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    ∀ᵐ output ∂volume, ∀ f : Configuration d M.lineCount → ℝ,
      (∑' initial : {initial // first.extendedAERealization.flowMap query initial = output},
        f initial.1) =
      ∑' initial : {initial // second.extendedAERealization.flowMap query initial = output},
        f initial.1 := by
  have allTimes := first.extendedAERealization.ae_allTimes_eq_of_wellDefinedAE
    second.extendedAERealization first.part1.1
  exact ae_rawFiber_sum_congr_of_nullImages volume volume
    (first.extendedAERealization.flowMap query) (second.extendedAERealization.flowMap query)
    (allTimes.mono (fun _ agrees => agrees query))
    (fun exceptional null => first.volume_extendedAEFlowMap_image_eq_zero
      hd he query exceptional null)
    (fun exceptional null => second.volume_extendedAEFlowMap_image_eq_zero
      hd he query exceptional null)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
