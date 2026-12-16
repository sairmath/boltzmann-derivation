module

public import Boltzmann.HardSphere.AlexanderMatchingCenteredComparison
public import Boltzmann.HardSphere.AlexanderMatchingFixedBackwardReconstruction
public import Boltzmann.HardSphere.AlexanderMatchingTopologicalCharts

/-!
# Actual smooth chart transitions to a larger matching radius

When the target matching chart has a larger radius, its starting anchor
lies earlier than the source anchor. Actual centered comparison identifies
the latter with the target candidate at the positive difference of radii.
The genuine fixed-mask backward reconstruction then recovers the earlier
anchor, using pair inverse laws only for roots strictly in that past.

The already constructed partial homeomorphisms make their actual
transition continuous at the overlap anchor. Composing the target root
mask's proved local constancy with that continuity stabilizes the mask on
a genuine ambient neighborhood. No smoothness of the inverse transition
is assumed. The resulting actual transition is locally the raw smooth
fixed backward formula, on whose genuine reversed-input raw carrier its
base point has already been proved to lie.

The chart witnesses supplying total off-source extensions are arbitrary
and remain separate from both observed anchors. Openness removes those
fallbacks only on a proved neighborhood inside the actual chart domains.
No root ordering, nonsimultaneity, global physical extension or supplied
inverse identity is used. Simultaneous disjoint internal roots survive.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open scoped Topology

/-- The fixed backward formula selected by the actual target anchor is
smooth at the source anchor of two overlapping charts with larger target
radius. Its reversed raw hypotheses follow from the true target matching
output, not from an assumed inverse-domain or backward-anchor test. -/
theorem contDiffAt_matchingFixedBackwardBranch_at_radius_sub
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) (radius : δ < η) :
    ContDiffAt ℝ ⊤ (fun X : Boltzmann.Configuration d N =>
      matchingFixedBackwardBranch ε L (matchingRootSideMask ε L V.1 (η - δ))
        X (η - δ)) W.1 := by
  let t : Icc (0 : ℝ) (2 * η) := ⟨η - δ, by
    constructor <;> linarith only [radius, hδ, hη]⟩
  have physical := matchingRealCandidate_at_radius_sub_eq_anchor hε hη hδ
    L M V W same.symm radius.le
  have raw := matchingRealCandidate_mem_reversed_matchingRawBranchDomain V.property t
  change reverseConfigurationVelocities (matchingRealCandidate ε L V.1 (η - δ)) ∈
    matchingRawBranchDomain ε L (matchingRootSideMask ε L V.1 (η - δ)) at raw
  rw [physical] at raw
  have joint := contDiffAt_matchingFixedBackwardBranch ε L
    (matchingRootSideMask ε L V.1 (η - δ)) (W.1, η - δ) raw
  exact joint.comp W.1
    (show ContDiffAt ℝ ⊤ (fun X : Boltzmann.Configuration d N => (X, η - δ)) W.1 by
      fun_prop)

/-- The actual partial-homeomorphism transition to a strictly larger
target radius is smooth at every genuine overlap anchor. Target-mask
stability is transported through the actual continuous chart transition;
its smoothness is a conclusion, never a prerequisite for that transport. -/
theorem contDiffAt_matchingTopologicalChart_transition_of_radius_lt
    {d N m n : ℕ} {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (M : CollisionLabelMatching N m) (L : CollisionLabelMatching N n)
    (sourceWitness : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (targetWitness : matchingChronologyDomain (d := d) ε (2 * η) L)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (V : matchingChronologyDomain (d := d) ε (2 * η) L)
    (same : matchingCenteredQuotientEvaluation hε hδ M W =
      matchingCenteredQuotientEvaluation hε hη L V) (radius : δ < η) :
    ContDiffAt ℝ ⊤ (fun X : Boltzmann.Configuration d N =>
      matchingTopologicalChart hε hη L targetWitness
        ((matchingTopologicalChart hε hδ M sourceWitness).symm X)) W.1 := by
  let sourceChart := matchingTopologicalChart hε hδ M sourceWitness
  let targetChart := matchingTopologicalChart hε hη L targetWitness
  let transition := fun X : Boltzmann.Configuration d N => targetChart (sourceChart.symm X)
  let t : Icc (0 : ℝ) (2 * η) := ⟨η - δ, by
    constructor <;> linarith only [radius, hδ, hη]⟩
  have inTarget : W.1 ∈ sourceChart.target := by
    rw [show sourceChart = matchingTopologicalChart hε hδ M sourceWitness from rfl,
      matchingTopologicalChart_target]
    exact W.property
  have inSource : sourceChart.symm W.1 ∈ targetChart.source := by
    dsimp only [sourceChart, targetChart]
    rw [matchingTopologicalChart_symm_apply, same, matchingTopologicalChart_source]
    exact ⟨V, rfl⟩
  have atBase : transition W.1 = V.1 := by
    change matchingTopologicalChart hε hη L targetWitness
      ((matchingTopologicalChart hε hδ M sourceWitness).symm W.1) = V.1
    rw [matchingTopologicalChart_symm_apply, same, matchingTopologicalChart_apply_center]
  have continuousTransition : ContinuousAt transition W.1 :=
    (targetChart.continuousAt inSource).comp
      (x := W.1) (f := fun X : Boltzmann.Configuration d N => sourceChart.symm X)
      (sourceChart.continuousAt_symm inTarget)
  have offRoot : ∀ e, η - δ ≠ oneCollisionTime ε (L.left e) (L.right e) V.1 :=
    matchingSelectedRoot_ne_radius_sub_of_center_eq hε hη hδ L M V W same.symm radius.le
  have stable := matchingRootSideMask_eventuallyEq_of_ne_roots ε L (V.1, η - δ)
    (fun e => (V.property.2.2.1 e).1.ne')
    (fun e => (V.property.2.2.1 e).2.1.ne') offRoot
  have continuousObserved : ContinuousAt
      (fun X : Boltzmann.Configuration d N => (transition X, η - δ)) W.1 :=
    continuousTransition.prodMk continuousAt_const
  have observed : Tendsto (fun X : Boltzmann.Configuration d N => (transition X, η - δ))
      (𝓝 W.1) (𝓝 (V.1, η - δ)) := by
    simpa only [atBase] using continuousObserved.tendsto
  have nearbyMask : ∀ᶠ X : Boltzmann.Configuration d N in 𝓝 W.1,
      matchingRootSideMask ε L (transition X) (η - δ) =
        matchingRootSideMask ε L V.1 (η - δ) := observed.eventually stable
  have nearbyTarget : ∀ᶠ X : Boltzmann.Configuration d N in 𝓝 W.1,
      X ∈ sourceChart.target := sourceChart.open_target.mem_nhds inTarget
  have nearbySource : ∀ᶠ X : Boltzmann.Configuration d N in 𝓝 W.1,
      sourceChart.symm X ∈ targetChart.source :=
    (sourceChart.continuousAt_symm inTarget).tendsto.eventually
      (targetChart.open_source.mem_nhds inSource)
  have equality : transition =ᶠ[𝓝 W.1]
      (fun X : Boltzmann.Configuration d N =>
        matchingFixedBackwardBranch ε L (matchingRootSideMask ε L V.1 (η - δ))
          X (η - δ)) := by
    filter_upwards [nearbyTarget, nearbySource, nearbyMask] with X target source mask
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
    have evaluated : transition X = Y.1 := by
      change targetChart (sourceChart.symm X) = Y.1
      rw [← represents]
      exact matchingTopologicalChart_apply_center hε hη L targetWitness Y
    have sameMask : matchingRootSideMask ε L Y.1 (η - δ) =
        matchingRootSideMask ε L V.1 (η - δ) := by
      simpa only [evaluated] using mask
    have physical := matchingRealCandidate_at_radius_sub_eq_anchor hε hη hδ
      L M Y ⟨X, member⟩ sameCenter.symm radius.le
    have reconstructed := matchingFixedBackwardBranch_matchingRealCandidate Y.property t
    change matchingFixedBackwardBranch ε L (matchingRootSideMask ε L Y.1 (η - δ))
      (matchingRealCandidate ε L Y.1 (η - δ)) (η - δ) = Y.1 at reconstructed
    rw [physical, sameMask] at reconstructed
    exact evaluated.trans reconstructed.symm
  exact (contDiffAt_matchingFixedBackwardBranch_at_radius_sub hε hδ hη
    M L W V same radius).congr_of_eventuallyEq equality

end Boltzmann.HardSphere
