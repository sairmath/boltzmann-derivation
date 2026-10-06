module

public import Boltzmann.HardSphere.Section15PrescribedRawTransferIntegral
public import Boltzmann.HardSphere.Section5PrescribedReplayRawTransfer
public import Boltzmann.HardSphere.ModifiedAERawFiberSelectionIndependence

/-!
# The constructed prescribed and existing replay literal output fibers agree

Reuse the proved all-query input-AE flow agreement and BOTH actual forward
null-image laws. At each fixed query this gives one OUTPUT conull set
before all densities and nonnegative extended weights. Actual fiber
bijections preserve the original initial point in both directions, so
summability is transported rather than inferred from totalized sums.

This reconciles the two original identity-fallback interfaces, allowing
existing Chapter-5 supported integral results to be reused. Arbitrary
exceptional fallbacks, uniform output nullity over all times, a new support
identity or the geometric Definition-3.17 oracle are not asserted.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal ENNReal
noncomputable section

/-- BOTH derived null-image laws upgrade the proved input-AE agreement
to genuine original-input-preserving literal output-fiber equivalences. -/
theorem ae_section15Prescribed_rawFiber_equiv_section5Replay
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0) :
    let selection := alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    ∀ᵐ output ∂volume, ∃ equiv : {initial // selection.flowMap query initial = output} ≃
      {initial // replay.flowMap query initial = output},
        (∀ initial, (equiv initial).1 = initial.1) ∧
        (∀ initial, (equiv.symm initial).1 = initial.1) := by
  let selection := alexanderFiniteCanonicalSelection dimension positive
    (section15PrescribedHistoryGoverning labels)
  let replay := alexanderModifiedDynamicsRegularRealization dimension positive
    (section5CausalReplayGoverning labels)
  have equal : selection.flowMap query =ᵐ[volume] replay.flowMap query := by
    filter_upwards [ae_section15ConstructedPrescribedSelection_eq_section5Replay
      wf dimension positive labels] with initial agreement
    exact agreement (fun _ state => state) query
  have selectionFinite : ∀ initial (outside : initial ∉ selection.exceptional),
      (collisionTimesUpTo epsilon (selection.certificate initial outside).trajectory query).Finite :=
    fun initial outside => alexanderFiniteCanonicalSelection_finite dimension positive
      (section15PrescribedHistoryGoverning labels) initial outside query
  have replayFinite : ∀ initial (outside : initial ∉ replay.asAERealization.exceptional),
      (collisionTimesUpTo epsilon
        (replay.asAERealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside
    exact ((replay.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside query).collisionTimesFinite
  have mapEq : replay.asAERealization.flowMap query = replay.flowMap query :=
    funext (replay.asAERealization_flowMap query)
  apply ae_rawFiber_equiv_of_nullImages volume volume
    (selection.flowMap query) (replay.flowMap query) equal
  · exact selection.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive
      query selectionFinite
  · intro exceptional null
    rw [← mapEq]
    exact replay.asAERealization.volume_flowMap_image_eq_zero_of_finiteCollisions
      (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive
      query replayFinite exceptional null

/-- ONE output conull set precedes every real density and every possibly
infinite nonnegative weight. The original sums and real summability agree. -/
theorem ae_section15Prescribed_rawFiber_weights_eq_section5Replay
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0) :
    let selection := alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    ∀ᵐ output ∂volume,
      (∀ density : Configuration d data.incidence.lineCount → ℝ,
        ((∑' initial : {initial // selection.flowMap query initial = output}, density initial.1) =
          ∑' initial : {initial // replay.flowMap query initial = output}, density initial.1) ∧
        (Summable (fun initial : {initial // selection.flowMap query initial = output} =>
          density initial.1) ↔ Summable (fun initial :
            {initial // replay.flowMap query initial = output} => density initial.1))) ∧
      (∀ weight : Configuration d data.incidence.lineCount → ℝ≥0∞,
        (∑' initial : {initial // selection.flowMap query initial = output}, weight initial.1) =
          ∑' initial : {initial // replay.flowMap query initial = output}, weight initial.1) := by
  filter_upwards [ae_section15Prescribed_rawFiber_equiv_section5Replay
    wf dimension positive labels query] with output fibers
  obtain ⟨equiv, reader, _inverseReader⟩ := fibers
  constructor
  · intro density
    constructor
    · exact (tsum_congr (fun initial => congrArg density (reader initial).symm)).trans
        (equiv.tsum_eq (fun initial => density initial.1))
    · have values : (fun initial => density (equiv initial).1) =
          (fun initial => density initial.1) :=
        funext (fun initial => congrArg density (reader initial))
      simpa only [Function.comp_def, values] using
        (equiv.summable_iff (f := fun initial => density initial.1))
  · intro weight
    exact (tsum_congr (fun initial => congrArg weight (reader initial).symm)).trans
      (equiv.tsum_eq (fun initial => weight initial.1))

/-- Every original nonnegative weighted raw integral, including arbitrary
support indicators and infinite values, agrees between the two interfaces. -/
theorem section15Prescribed_lintegral_rawFiber_eq_section5Replay
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0)
    (weight : Configuration d data.incidence.lineCount → ℝ≥0∞) :
    (∫⁻ output, ∑' initial : {initial //
      (alexanderFiniteCanonicalSelection dimension positive
        (section15PrescribedHistoryGoverning labels)).flowMap query initial = output},
          weight initial.1) =
      ∫⁻ output, ∑' initial : {initial //
        (alexanderModifiedDynamicsRegularRealization dimension positive
          (section5CausalReplayGoverning labels)).flowMap query initial = output},
            weight initial.1 := by
  apply lintegral_congr_ae
  filter_upwards [ae_section15Prescribed_rawFiber_weights_eq_section5Replay
    wf dimension positive labels query] with output agrees
  exact agrees.2 weight

end
end Boltzmann.HardSphere
