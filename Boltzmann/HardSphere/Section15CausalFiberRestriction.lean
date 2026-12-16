module

public import Boltzmann.HardSphere.Section15CausalDensityAlgebra

/-!
# The actual E/T fiber difference is supported on the input bad domain

Source: (3.4), (4.7)--(4.8), and the error restriction preceding (3.20).
Both maps, both physical preimage subtypes, the original density, and the
original configuration carrier are retained. The exceptional disagreement
set is removed using BOTH genuine forward null-image laws. Its complement
gives equality of the supported sums uniformly in every density.

For integrable inputs the already proved absolute convergence justifies
the good/bad splitting. Thus the full signed E/T difference equals the
same difference on the bad-domain indicator. A separate integral triangle
estimate then bounds it by twice the input bad-domain mass. The actual
off-domain map coincidence remains an explicit premise to be discharged
by a dynamical cap argument, not an assumed molecular majorant or a new
definition of an error function. No claim of (3.20) closure is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

/-- Two genuine physical selections, possibly with different rules, have
the same off-bad-domain density sums on ONE output AE set, uniformly in
the density. No summability is asserted for an arbitrary density. -/
theorem section15_ae_rawFiber_compl_density_eq_of_agree
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {firstRule secondRule : ModifiedGoverningProperty d M.lineCount epsilon}
    (first : ModifiedDynamicsAERealization epsilon firstRule)
    (second : ModifiedDynamicsAERealization epsilon secondRule) (query : ℝ≥0)
    (firstFinite : ∀ initial (outside : initial ∉ first.exceptional),
      (collisionTimesUpTo epsilon (first.certificate initial outside).trajectory query).Finite)
    (secondFinite : ∀ initial (outside : initial ∉ second.exceptional),
      (collisionTimesUpTo epsilon (second.certificate initial outside).trajectory query).Finite)
    (badDomain : Set (Configuration d M.lineCount))
    (agree : ∀ᵐ initial ∂volume, initial ∉ badDomain →
      first.flowMap query initial = second.flowMap query initial) :
    ∀ᵐ output ∂volume, ∀ density : Configuration d M.lineCount → ℝ,
      (∑' initial : {initial // first.flowMap query initial = output},
        badDomainᶜ.indicator density initial.1) =
      ∑' initial : {initial // second.flowMap query initial = output},
        badDomainᶜ.indicator density initial.1 := by
  classical
  let disagreement := {initial | initial ∉ badDomain ∧
    first.flowMap query initial ≠ second.flowMap query initial}
  have disagreementNull : volume disagreement = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [agree] with initial same member
    exact member.2 (same member.1)
  filter_upwards
    [measure_eq_zero_iff_ae_notMem.mp
      (first.volume_flowMap_image_eq_zero_of_finiteCollisions
        hd he query firstFinite disagreement disagreementNull),
     measure_eq_zero_iff_ae_notMem.mp
      (second.volume_flowMap_image_eq_zero_of_finiteCollisions
        hd he query secondFinite disagreement disagreementNull)]
    with output outsideFirst outsideSecond
  intro density
  change (∑' initial : ({initial | first.flowMap query initial = output} :
      Set (Configuration d M.lineCount)), badDomainᶜ.indicator density initial.1) =
    ∑' initial : ({initial | second.flowMap query initial = output} :
      Set (Configuration d M.lineCount)), badDomainᶜ.indicator density initial.1
  rw [tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro initial
  by_cases bad : initial ∈ badDomain
  · simp [Set.indicator, bad]
  · by_cases firstOutput : first.flowMap query initial = output
    · have same : first.flowMap query initial = second.flowMap query initial := by
        by_contra different
        exact outsideFirst ⟨initial, ⟨bad, different⟩, firstOutput⟩
      have secondOutput := same.symm.trans firstOutput
      simp [firstOutput, secondOutput]
    · have secondOutput : second.flowMap query initial ≠ output := by
        intro secondOutput
        have same : first.flowMap query initial = second.flowMap query initial := by
          by_contra different
          exact outsideSecond ⟨initial, ⟨bad, different⟩, secondOutput⟩
        exact firstOutput (same.trans secondOutput)
      simp [firstOutput, secondOutput]

variable {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
  (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
  (causal : ModifiedDynamicsAERealization (d := d) (N := M.lineCount) epsilon
    (section15CausalHistoryGoverning reading Lambda Gamma))
  (causalFinite : ∀ initial (outside : initial ∉ causal.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (causal.certificate initial outside).trajectory query).Finite)
  (extended : ModifiedDynamicsAERealization epsilon (extendedGoverningProperty d M.lineCount epsilon))
  (extendedFinite : ∀ initial (outside : initial ∉ extended.exceptional) (query : ℝ≥0),
    (collisionTimesUpTo epsilon (extended.certificate initial outside).trajectory query).Finite)

include hd he reading Lambda Gamma causal causalFinite extended extendedFinite

/-- Actual input map agreement outside the measurable bad domain gives
equality of the FULL original signed error and its restricted-density
version. All analytic laws and both discarded null images are derived. -/
theorem section15_ae_extended_sub_causal_eq_restricted
    (query : ℝ≥0) (badDomain : Set (Configuration d M.lineCount))
    (measurableBad : MeasurableSet badDomain)
    (agree : ∀ᵐ initial ∂volume, initial ∉ badDomain →
      extended.flowMap query initial = causal.flowMap query initial)
    (density : Configuration d M.lineCount → ℝ) (integrable : Integrable density) :
    ∀ᵐ output ∂volume,
      (∑' initial : {initial // extended.flowMap query initial = output}, density initial.1) -
        (∑' initial : {initial // causal.flowMap query initial = output}, density initial.1) =
      (∑' initial : {initial // extended.flowMap query initial = output},
        badDomain.indicator density initial.1) -
      ∑' initial : {initial // causal.flowMap query initial = output},
        badDomain.indicator density initial.1 := by
  obtain ⟨extension, measurableExtension, represents⟩ :=
    exists_measurable_bareExtended_query_extension (M := M) hd he
  have extendedMeasurable : AEMeasurable (extended.flowMap query) volume := by
    apply (measurableExtension.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
    filter_upwards [represents, measure_eq_zero_iff_ae_notMem.mp extended.exceptional_null]
      with initial represent outside
    exact (represent (extended.certificate initial outside) query
      ⟨(extended.certificate initial outside).admissible, extendedFinite initial outside query⟩).trans
      (extended.flowMapWithFallback_apply_of_not_mem (fun _ state => state) query initial outside).symm
  have eBad := extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside => extendedFinite initial outside query)
    extendedMeasurable (badDomain.indicator density) (integrable.indicator measurableBad)
  have eGood := extended.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    hd he query (fun initial outside => extendedFinite initial outside query)
    extendedMeasurable (badDomainᶜ.indicator density) (integrable.indicator measurableBad.compl)
  have tAdd := causal.section15_ae_causal_rawFiber_transfer_add
    hd he reading Lambda Gamma causalFinite query
    (badDomain.indicator density) (badDomainᶜ.indicator density)
    (integrable.indicator measurableBad) (integrable.indicator measurableBad.compl)
  have supported := extended.section15_ae_rawFiber_compl_density_eq_of_agree
    hd he causal query (fun initial outside => extendedFinite initial outside query)
    (fun initial outside => causalFinite initial outside query) badDomain agree
  have split (initial : Configuration d M.lineCount) :
      badDomain.indicator density initial + badDomainᶜ.indicator density initial = density initial := by
    classical
    by_cases member : initial ∈ badDomain <;> simp [member]
  filter_upwards [eBad.1, eGood.1, tAdd, supported] with output eBadSum eGoodSum tSplit common
  have badNorm : Summable (fun initial : {initial // extended.flowMap query initial = output} =>
      ‖badDomain.indicator density initial.1‖) := by
    simpa only [Real.norm_eq_abs] using eBadSum
  have goodNorm : Summable (fun initial : {initial // extended.flowMap query initial = output} =>
      ‖badDomainᶜ.indicator density initial.1‖) := by
    simpa only [Real.norm_eq_abs] using eGoodSum
  have eSplit := badNorm.of_norm.tsum_add goodNorm.of_norm
  simp_rw [split] at eSplit tSplit
  rw [eSplit, tSplit, common density]
  ring

/-- The genuine full E/T raw-fiber error is bounded by twice the original
input mass on the bad domain, once actual off-domain coincidence is proved.
This does not supply the separate exact-root molecular majorant. -/
theorem section15_integral_abs_extended_sub_causal_le_restricted
    (query : ℝ≥0) (badDomain : Set (Configuration d M.lineCount))
    (measurableBad : MeasurableSet badDomain)
    (agree : ∀ᵐ initial ∂volume, initial ∉ badDomain →
      extended.flowMap query initial = causal.flowMap query initial)
    (density : Configuration d M.lineCount → ℝ) (integrable : Integrable density) :
    (∫ output, |(∑' initial : {initial // extended.flowMap query initial = output}, density initial.1) -
      ∑' initial : {initial // causal.flowMap query initial = output}, density initial.1|) ≤
      2 * ∫ initial in badDomain, |density initial| := by
  have restricted := causal.section15_ae_extended_sub_causal_eq_restricted
    hd he reading Lambda Gamma causalFinite extended extendedFinite
    query badDomain measurableBad agree density integrable
  have integralEq := integral_congr_ae (restricted.mono fun _ equal => congrArg abs equal)
  rw [integralEq]
  exact causal.section15_integral_abs_extended_sub_causal_restricted_le
    hd he reading Lambda Gamma causalFinite extended extendedFinite
    query badDomain measurableBad density integrable

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
