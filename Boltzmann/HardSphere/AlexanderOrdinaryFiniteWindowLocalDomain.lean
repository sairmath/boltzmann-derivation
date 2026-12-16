module

public import Boltzmann.HardSphere.AlexanderOrdinaryFiniteWindowDomain
public import Boltzmann.HardSphere.AlexanderMatchingTopologicalCharts
public import Boltzmann.HardSphere.AlexanderMatchingEndcaps
public import Boltzmann.HardSphere.AlexanderOriginalLocalTimeTranslation

/-!
# Actual open local existence neighborhoods in the full ordinary quotient

Every point of an actual matching chart has a literal local original
trajectory on an open interval strictly containing the chart's whole
closed centered window. The genuine free endcaps supply the strict
extension; initial contacts and simultaneous disjoint contacts stay in
scope. Thus the full ordinary quotient is locally covered by open sets
contained in positive two-sided finite-window existence domains.

This is uniform local existence near each initial class. It is not yet
openness of the entire existence domain for an arbitrary fixed horizon;
that requires finite continuation through successive actual local blocks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- A genuine matching chart's entire open source lies in the literal
finite-window existence domain at its positive half-horizon. The larger
open original interval is constructed from the actual free endcaps. -/
theorem matchingTopologicalChart_source_subset_ordinaryFiniteWindowDomain
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    (matchingTopologicalChart hε hδ M witness).source ⊆
      alexanderOrdinaryFiniteWindowDomain d N hε ⟨δ, hδ.le⟩ := by
  intro q member
  rw [matchingTopologicalChart_source] at member
  obtain ⟨W, rfl⟩ := member
  obtain ⟨a, b, left, right, _window, original⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  refine ⟨fun t => matchingRealCandidate ε M W.1 (δ + t), a - δ, b - δ,
    by change a - δ < -δ; linarith only [left],
    by change δ < b - δ; linarith only [right],
    original.translateTime δ,
    matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩, ?_, rfl⟩
  simp only [add_zero]
  rfl

/-- Every full ordinary quotient point has an actual open neighborhood
admitting original dynamics on one common positive two-sided window.
Neither local existence nor an open-domain certificate is supplied by a caller. -/
theorem exists_open_subset_alexanderOrdinaryFiniteWindowDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : AlexanderCollisionQuotient d N ε hε) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ U : Set (AlexanderCollisionQuotient d N ε hε),
      IsOpen U ∧ q ∈ U ∧ U ⊆ alexanderOrdinaryFiniteWindowDomain d N hε T := by
  obtain ⟨e, member, source⟩ := exists_alexanderMatchingAtlas_chart hε q
  obtain ⟨m, M, δ, hδ, witness, rfl⟩ := member
  exact ⟨⟨δ, hδ.le⟩, hδ, (matchingTopologicalChart hε hδ M witness).source,
    (matchingTopologicalChart hε hδ M witness).open_source, source,
    matchingTopologicalChart_source_subset_ordinaryFiniteWindowDomain hε hδ M witness⟩

/-- Zero-horizon original existence is the entire ordinary quotient,
including actual nongrazing collision classes. This follows from the
constructed positive local windows, not a convention in the definition. -/
theorem alexanderOrdinaryFiniteWindowDomain_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderOrdinaryFiniteWindowDomain d N hε 0 = univ := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨T, _positive, U, _open, member, subset⟩ :=
    exists_open_subset_alexanderOrdinaryFiniteWindowDomain hε q
  exact alexanderOrdinaryFiniteWindowDomain_antitone hε (show 0 ≤ T from zero_le) (subset member)

end Boltzmann.HardSphere
