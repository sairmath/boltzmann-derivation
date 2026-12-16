module

public import Boltzmann.HardSphere.Section5CausalReplayAETransport
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers

/-!
# Signed and nonnegative replay transport for the constructed Alexander flows

Source: Definitions 3.15--3.17 and Remark 3.16, printed pages 29--30,
and the coordinate component of (5.15), page 41, arXiv:2408.07818v3.
The existing Alexander construction supplies both exact typed replay flows.
Its same stored certificates have finite histories by the proved regularity
theorem. A private AE view preserves their exceptional set, certificates
and identity fallback pointwise, so the output-AE replay transport applies.

The conclusion uses the original constructed regular raw maps. One fixed-query
output AE set precedes all real and ENNReal densities. Signed convergence
comes separately from their existing actual finite-fiber theorem, not from
equality of totalized sums. No realization or finite-history premise remains.

The original Footnote-6 geometric prescription, physical support and Penrose
multipliers are still independent obligations. This is not full (5.15),
P3.25 or chapter closure, and asserts no all-query output AE set or finiteness
of arbitrary ENNReal-valued sums.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5CausalReplayAlexander

open Boltzmann.Molecule MeasureTheory
open scoped NNReal ENNReal

noncomputable section

private def aeRealization {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (labels : NormalizedLineLabeling data.incidence)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon) :
    ModifiedDynamicsAERealization epsilon (section5CausalReplayGoverning (d := d) labels) where
  exceptional := (alexanderModifiedDynamicsRegularRealization dimension diameter
    (section5CausalReplayGoverning labels)).exceptional
  exceptional_null := (alexanderModifiedDynamicsRegularRealization dimension diameter
    (section5CausalReplayGoverning labels)).exceptional_null
  certificate := (alexanderModifiedDynamicsRegularRealization dimension diameter
    (section5CausalReplayGoverning labels)).certificate

private theorem finiteCollisions {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (labels : NormalizedLineLabeling data.incidence)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon) (horizon : ℝ≥0)
    (initial : Configuration d data.incidence.lineCount)
    (outside : initial ∉ (aeRealization labels dimension diameter).exceptional) :
    (collisionTimesUpTo epsilon
      ((aeRealization labels dimension diameter).certificate initial outside).trajectory
      horizon).Finite :=
  (((aeRealization labels dimension diameter).certificate initial outside
    ).regularTrajectoryOn_of_notMem_exceptional outside horizon).collisionTimesFinite

private theorem flowMap_eq {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (labels : NormalizedLineLabeling data.incidence)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon) (query : ℝ≥0)
    (initial : Configuration d data.incidence.lineCount) :
    (aeRealization labels dimension diameter).flowMap query initial =
      (alexanderModifiedDynamicsRegularRealization dimension diameter
        (section5CausalReplayGoverning labels)).flowMap query initial := by
  classical
  let regular := alexanderModifiedDynamicsRegularRealization dimension diameter
    (section5CausalReplayGoverning labels)
  by_cases bad : initial ∈ regular.exceptional
  · have notOutside : ¬ initial ∉ regular.exceptional := not_not.mpr bad
    change (if outside : initial ∉ regular.exceptional then
      (regular.certificate initial outside).trajectory query else initial) =
      regular.extendTrajectory (fun state _ => state) initial query
    simp only [dite_eq_right notOutside, ModifiedDynamicsRegularRealization.extendTrajectory,
      dite_eq_left bad]
  · change (if outside : initial ∉ regular.exceptional then
      (regular.certificate initial outside).trajectory query else initial) =
      regular.extendTrajectory (fun state _ => state) initial query
    rw [dite_eq_left bad, regular.extendTrajectory_eq_certificate _ bad]

/-- Existing constructed replay flows have covariant raw sums on ONE
fixed-query output AE set before ALL real and ENNReal densities. Both signed
series actually converge by the original finite-fiber producer. -/
theorem ae_rawFiber_sum_and_summability
    {sourceData targetData : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (iso : MoleculeDataIso sourceData targetData)
    (wellFormed : sourceData.WellFormed)
    {sourceLabels : NormalizedLineLabeling sourceData.incidence}
    {targetLabels : NormalizedLineLabeling targetData.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon) (query : ℝ≥0) :
    let source := alexanderModifiedDynamicsRegularRealization dimension diameter
      (section5CausalReplayGoverning sourceLabels)
    let target := alexanderModifiedDynamicsRegularRealization dimension diameter
      (section5CausalReplayGoverning targetLabels)
    let P := iso.configurationEquiv d
    ∀ᵐ output : Configuration d targetData.incidence.lineCount ∂volume,
      (∀ density : Configuration d sourceData.incidence.lineCount → ℝ,
        Summable (fun initial : {z // source.flowMap query z = P output} => density initial.1) ∧
        Summable (fun initial : {z // target.flowMap query z = output} => density (P initial.1)) ∧
        (∑' initial : {z // source.flowMap query z = P output}, density initial.1) =
          ∑' initial : {z // target.flowMap query z = output}, density (P initial.1)) ∧
      (∀ density : Configuration d sourceData.incidence.lineCount → ℝ≥0∞,
        (∑' initial : {z // source.flowMap query z = P output}, density initial.1) =
          ∑' initial : {z // target.flowMap query z = output}, density (P initial.1)) := by
  let source := aeRealization sourceLabels dimension diameter
  let target := aeRealization targetLabels dimension diameter
  have sourceFlow : source.flowMap query =
      (alexanderModifiedDynamicsRegularRealization dimension diameter
        (section5CausalReplayGoverning sourceLabels)).flowMap query :=
    funext (flowMap_eq sourceLabels dimension diameter query)
  have targetFlow : target.flowMap query =
      (alexanderModifiedDynamicsRegularRealization dimension diameter
        (section5CausalReplayGoverning targetLabels)).flowMap query :=
    funext (flowMap_eq targetLabels dimension diameter query)
  have positive : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) dimension
  have realSums := Section5CausalReplayAE.ae_rawFiber_sum_covariant
    iso wellFormed compatible source target query
    (finiteCollisions sourceLabels dimension diameter query)
    (finiteCollisions targetLabels dimension diameter query)
    positive diameter query le_rfl (E := ℝ)
  have nonnegativeSums := Section5CausalReplayAE.ae_rawFiber_sum_covariant
    iso wellFormed compatible source target query
    (finiteCollisions sourceLabels dimension diameter query)
    (finiteCollisions targetLabels dimension diameter query)
    positive diameter query le_rfl (E := ℝ≥0∞)
  dsimp only
  filter_upwards [realSums, nonnegativeSums] with output realEqual nonnegativeEqual
  constructor
  · intro density
    refine ⟨summable_alexanderModifiedFlow_fiber dimension diameter
      (section5CausalReplayGoverning sourceLabels) query density
      (iso.configurationEquiv d output),
      summable_alexanderModifiedFlow_fiber dimension diameter
        (section5CausalReplayGoverning targetLabels) query
        (fun initial => density (iso.configurationEquiv d initial)) output, ?_⟩
    have equal := realEqual density
    change (∑' initial : {z // source.flowMap query z = iso.configurationEquiv d output},
      density initial.1) =
        ∑' initial : {z // target.flowMap query z = output},
          density (iso.configurationEquiv d initial.1) at equal
    rw [sourceFlow, targetFlow] at equal
    exact equal
  · intro density
    have equal := nonnegativeEqual density
    change (∑' initial : {z // source.flowMap query z = iso.configurationEquiv d output},
      density initial.1) =
        ∑' initial : {z // target.flowMap query z = output},
          density (iso.configurationEquiv d initial.1) at equal
    rw [sourceFlow, targetFlow] at equal
    exact equal

end

end Boltzmann.HardSphere.Section5CausalReplayAlexander
