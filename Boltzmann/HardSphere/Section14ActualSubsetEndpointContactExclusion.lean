module

public import Boltzmann.HardSphere.Section5ActualAEPartialDynamics
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion

/-!
# Fixed-endpoint contact exclusion on the original subset inputs

The actual causal Alexander certificates have finite histories by the proved
BFK construction. Their concrete AE realization keeps the same selected
certificate and stationary exceptional fallback. The existing backward-null
theorem therefore excludes radius contact at a fixed physical query.

The genuine subset configuration and product charts lift this statement to
one whole-input conull set before every original subset and physical pair.
This is the endpoint predecessor for the real extra-O source in (5.85):
absence of collisions alone would not exclude disabled precontacts in the
ungated Footnote 7 condition. The query is fixed before AE; no all-times
exclusion, arbitrary fixed-fiber restriction or BODY implication is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal

noncomputable section

private def actualCausalAERealization {d K : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ModifiedDynamicsAERealization (d := d) (N := K) epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) where
  exceptional := alexanderDynamicalExceptionalSet d K epsilon
  exceptional_null := volume_alexanderDynamicalExceptionalSet positive
  certificate := (alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).certificate

private theorem actualCausalAERealization_query {d K : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (query : ℝ≥0) (initial : Configuration d K) :
    (actualCausalAERealization (K := K) hd positive Lambda Gamma).flowMap query initial =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory initial query := by
  by_cases outside : initial ∉ alexanderDynamicalExceptionalSet d K epsilon
  · simp only [actualCausalAERealization, ModifiedDynamicsAERealization.flowMap,
      ModifiedDynamicsAERealization.flowMapWithFallback,
      ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory,
      alexanderModifiedDynamicsRegularRealization, dite_eq_left outside, dite_eq_right outside]
  · have inside : initial ∈ alexanderDynamicalExceptionalSet d K epsilon :=
      not_not.mp outside
    simp only [actualCausalAERealization, ModifiedDynamicsAERealization.flowMap,
      ModifiedDynamicsAERealization.flowMapWithFallback,
      ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory,
      alexanderModifiedDynamicsRegularRealization, dite_eq_right outside, dite_eq_left inside]

private theorem ae_actualCausalQuery_noContact {d K : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0) :
    ∀ᵐ initial : Configuration d K ∂volume, ∀ first second : Fin K,
      dist (Boltzmann.position
        ((alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
            initial query first))
        (Boltzmann.position
          ((alexanderModifiedDynamicsRegularRealization hd positive
            (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory
              initial query second)) ≠ epsilon := by
  let carrier := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin K × Fin K // pair.1 ≠ pair.2})
  let actual := actualCausalAERealization (K := K) hd positive Lambda Gamma
  have finiteHistory : ∀ initial (outside : initial ∉ actual.exceptional),
      (collisionTimesUpTo epsilon (actual.certificate initial outside).trajectory query).Finite := by
    intro initial outside
    exact ((actual.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside query).collisionTimesFinite
  have clean := actual.ae_flowMap_allPairs_noContact_of_finiteCollisions (M := carrier)
    (by omega) positive query finiteHistory
  filter_upwards [clean] with initial noContact
  intro first second
  rw [← actualCausalAERealization_query hd positive Lambda Gamma query initial]
  exact noContact first second

/-- At each fixed physical query, one original whole-volume conull set
excludes every radius contact in every literal selected subset. The actual
causal trajectory, original subset chart and all physical pairs are retained. -/
theorem ae_allSubset_noContactAt {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ lambda : Definition51ParticleSubset N,
        ∀ first second : Fin (Fintype.card (Definition51SubsetLabel lambda)),
          dist (Boltzmann.position (subsetRawTrajectory hd positive Lambda Gamma lambda
            (definition51RestrictConfiguration lambda initial) query first))
            (Boltzmann.position (subsetRawTrajectory hd positive Lambda Gamma lambda
              (definition51RestrictConfiguration lambda initial) query second)) ≠ epsilon := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  rw [ae_all_iff]
  intro lambda
  letI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have clean := ae_actualCausalQuery_noContact
    (K := Fintype.card (Definition51SubsetLabel lambda)) hd positive Lambda Gamma query
  have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv
    d lambda).quasiMeasurePreserving
  have selected := MeasureTheory.QuasiMeasurePreserving.fst split
  have composed := (measurePreserving_definition51SubsetConfigurationEquiv
    d lambda).quasiMeasurePreserving.comp selected
  exact composed.ae clean

end
end Boltzmann.HardSphere.Section5ActualAE
