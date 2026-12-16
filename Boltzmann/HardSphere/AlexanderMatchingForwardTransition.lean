module

public import Boltzmann.HardSphere.AlexanderMatchingCenteredComparison
public import Boltzmann.HardSphere.AlexanderMatchingStableSectors
public import Boltzmann.HardSphere.AlexanderMatchingTopologicalCharts

/-!
# Actual smooth chart transitions to a smaller matching radius

For two genuine overlapping center charts with target radius no larger
than the source radius, the transition is the literal source matching
candidate at the difference of the radii. The smaller chart's actual
initial anchor is strictly separated, so this observation is off every
source root. The actual candidate therefore has a joint smooth fixed-
sector germ, even when its internal disjoint collisions are simultaneous.

Openness of the actual partial-homeomorphism source and target then
identifies its coordinate transition with that smooth germ on a genuine
ambient neighborhood. No differentiable chart compatibility, inverse
derivative, contact-free comparison or local realization is assumed.
The larger-target inverse direction remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- The literal forward elapsed-time coordinate map is smooth at an
overlap anchor when the target radius is no larger. Absence of a contact
at that elapsed time is derived from the actual other chart anchor. -/
theorem contDiffAt_matchingRealCandidate_at_radius_sub
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) (radius : η ≤ δ) :
    ContDiffAt ℝ ⊤ (fun X : Boltzmann.Configuration d N =>
      matchingRealCandidate ε M X (δ - η)) W.1 := by
  have joint := contDiffAt_matchingRealCandidate_of_ne_roots ε M (W.1, δ - η)
    (fun e => (W.property.2.2.1 e).1.ne')
    (fun e => (W.property.2.2.1 e).2.1.ne')
    (matchingSelectedRoot_ne_radius_sub_of_center_eq hε hδ hη M L W V same radius)
  exact joint.comp W.1
    (show ContDiffAt ℝ ⊤ (fun X : Boltzmann.Configuration d N => (X, δ - η)) W.1 by fun_prop)

/-- The actual partial-homeomorphism transition to a smaller-radius
chart is smooth at every genuine overlap anchor. The total off-source
fallbacks of the partial maps are removed only by a proved neighborhood
inside their actual open domains, not by a premise about those fallbacks. -/
theorem contDiffAt_matchingTopologicalChart_transition_of_radius_le
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (sourceWitness : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (targetWitness : matchingChronologyDomain (d := d) ε (2 * η) L)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) (radius : η ≤ δ) :
    ContDiffAt ℝ ⊤ (fun X : Boltzmann.Configuration d N =>
      matchingTopologicalChart hε hη L targetWitness
        ((matchingTopologicalChart hε hδ M sourceWitness).symm X)) W.1 := by
  let sourceChart := matchingTopologicalChart hε hδ M sourceWitness
  let targetChart := matchingTopologicalChart hε hη L targetWitness
  have inTarget : W.1 ∈ sourceChart.target := by
    rw [show sourceChart = matchingTopologicalChart hε hδ M sourceWitness from rfl,
      matchingTopologicalChart_target]
    exact W.property
  have inSource : sourceChart.symm W.1 ∈ targetChart.source := by
    dsimp only [sourceChart, targetChart]
    rw [matchingTopologicalChart_symm_apply, same, matchingTopologicalChart_source]
    exact ⟨V, rfl⟩
  have nearbyTarget : ∀ᶠ X : Boltzmann.Configuration d N in 𝓝 W.1,
      X ∈ sourceChart.target := sourceChart.open_target.mem_nhds inTarget
  have nearbySource : ∀ᶠ X : Boltzmann.Configuration d N in 𝓝 W.1,
      sourceChart.symm X ∈ targetChart.source :=
    (sourceChart.continuousAt_symm inTarget).tendsto.eventually
      (targetChart.open_source.mem_nhds inSource)
  have equality : (fun X : Boltzmann.Configuration d N =>
      targetChart (sourceChart.symm X)) =ᶠ[𝓝 W.1]
      (fun X => matchingRealCandidate ε M X (δ - η)) := by
    filter_upwards [nearbyTarget, nearbySource] with X target source
    have member : X ∈ matchingChronologyDomain ε (2 * δ) M := by
      simpa only [sourceChart, matchingTopologicalChart_target] using target
    obtain ⟨Y, represents⟩ : ∃ Y : matchingChronologyDomain ε (2 * η) L,
        matchingCenteredQuotientEvaluation hε hη L Y = sourceChart.symm X := by
      have inRange : sourceChart.symm X ∈ range (matchingCenteredQuotientEvaluation hε hη L) := by
        simpa only [targetChart, matchingTopologicalChart_source] using source
      exact inRange
    have sourceValue : sourceChart.symm X =
        matchingCenteredQuotientEvaluation hε hδ M ⟨X, member⟩ :=
      matchingTopologicalChart_symm_apply hε hδ M sourceWitness ⟨X, member⟩
    have sameCenter : matchingCenteredQuotientEvaluation hε hδ M ⟨X, member⟩ =
        matchingCenteredQuotientEvaluation hε hη L Y := sourceValue.symm.trans represents.symm
    rw [← represents]
    change matchingTopologicalChart hε hη L targetWitness
        (matchingCenteredQuotientEvaluation hε hη L Y) = _
    rw [matchingTopologicalChart_apply_center]
    exact (matchingRealCandidate_at_radius_sub_eq_anchor hε hδ hη M L
      ⟨X, member⟩ Y sameCenter radius).symm
  exact (contDiffAt_matchingRealCandidate_at_radius_sub hε hδ hη M L W V same radius).congr_of_eventuallyEq
    equality

end Boltzmann.HardSphere
