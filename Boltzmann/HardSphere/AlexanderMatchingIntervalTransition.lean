module

public import Boltzmann.HardSphere.AlexanderMatchingLocalFlow
public import Boltzmann.HardSphere.AlexanderOriginalIntervalTransition
public import Boltzmann.HardSphere.AlexanderMatchingEndcaps
public import Boltzmann.HardSphere.AlexanderOriginalLocalTimeTranslation

/-!
# Constructed literal interval witnesses for actual matching transitions

Two observations in one actual matching window are connected by the
genuine inverse-source/forward-target partial homeomorphism. Membership
in its source supplies a common genuine chart anchor. The existing free
endcaps then give one literal original trajectory on a larger open
interval, including both incoming observation states. This constructs
the interval-transition interface from physical matching trajectories;
no realization certificate is assumed for an arbitrary quotient map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Actual matching observation maps construct the literal original
interval-transition witnesses on their entire genuine open source. Both
observation offsets remain in the displayed closed centered window. -/
theorem originalIntervalTransition_matchingLocalFlow
    {d N m : ℕ} {ε δ a b c : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M)
    (firstTime : a - c ∈ Icc (-δ) δ)
    (secondTime : b - c ∈ Icc (-δ) δ) :
    OriginalIntervalTransition hε a b
      ((matchingLocalFlow hε hδ M witness (a - c)).symm.trans
        (matchingLocalFlow hε hδ M witness (b - c))) := by
  intro q member
  let chart := matchingTopologicalChart hε hδ M witness
  let first := matchingLocalFlow hε hδ M witness (a - c)
  let second := matchingLocalFlow hε hδ M witness (b - c)
  have sources : q ∈ first.target ∧ first.symm q ∈ second.source := member
  let p := first.symm q
  have inFirst : p ∈ first.source := first.map_target sources.1
  have inSecond : p ∈ second.source := sources.2
  obtain ⟨chartSource, firstShift⟩ :=
    (mem_matchingLocalFlow_source_iff hε hδ M witness (a - c) p).mp inFirst
  have secondShift :=
    ((mem_matchingLocalFlow_source_iff hε hδ M witness (b - c) p).mp inSecond).2
  have anchorDomain : chart p ∈ matchingChronologyDomain ε (2 * δ) M := by
    have mapped := chart.map_source chartSource
    rwa [matchingTopologicalChart_target] at mapped
  let W : matchingChronologyDomain (d := d) ε (2 * δ) M := ⟨chart p, anchorDomain⟩
  have center : matchingCenteredQuotientEvaluation hε hδ M W = p := by
    rw [← matchingTopologicalChart_symm_apply hε hδ M witness W]
    exact chart.left_inv chartSource
  have firstWindow : (a - c) + δ ∈ Icc (0 : ℝ) (2 * δ) := by
    constructor <;> linarith only [firstTime.1, firstTime.2]
  have secondWindow : (b - c) + δ ∈ Icc (0 : ℝ) (2 * δ) := by
    constructor <;> linarith only [secondTime.1, secondTime.2]
  let za := matchingOrdinaryConfigurationAt M W ⟨(a - c) + δ, firstWindow⟩
  let zb := matchingOrdinaryConfigurationAt M W ⟨(b - c) + δ, secondWindow⟩
  have atFirst : alexanderCollisionQuotientMk hε za = q := by
    have actual := matchingLocalFlow_apply_center hε hδ M witness W
      (a - c) firstShift firstWindow
    rw [center] at actual
    exact actual.symm.trans (first.right_inv sources.1)
  have atSecond : alexanderCollisionQuotientMk hε zb = second p := by
    have actual := matchingLocalFlow_apply_center hε hδ M witness W
      (b - c) secondShift secondWindow
    rw [center] at actual
    exact actual.symm
  obtain ⟨u, v, _left, _right, fullWindow, original⟩ :=
    matchingRealCandidate_original_neighborhood_closedHorizon W.property
  have firstInterior := fullWindow firstWindow
  have secondInterior := fullWindow secondWindow
  refine ⟨fun t => matchingRealCandidate ε M W.1 ((δ - c) + t),
    u - (δ - c), v - (δ - c), original.translateTime (δ - c),
    ?_, ?_, za, zb, ?_, ?_, atFirst, atSecond⟩
  · constructor <;> linarith only [firstInterior.1, firstInterior.2]
  · constructor <;> linarith only [secondInterior.1, secondInterior.2]
  · change matchingRealCandidate ε M W.1 ((δ - c) + a) =
      matchingRealCandidate ε M W.1 ((a - c) + δ)
    congr 1; ring
  · change matchingRealCandidate ε M W.1 ((δ - c) + b) =
      matchingRealCandidate ε M W.1 ((b - c) + δ)
    congr 1; ring

end Boltzmann.HardSphere
