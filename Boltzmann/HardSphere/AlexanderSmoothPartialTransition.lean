module

public import Boltzmann.HardSphere.AlexanderMatchingLocalFlow

/-!
# Smooth composition of actual partial quotient transitions

This internal regularity predicate uses the actual quotient topology and
the proved matching atlas. It records smoothness on the exact open source
and of the genuine inverse on the exact open target. Composition retains
both carrier tests and uses the actual inverse order. Physical matching
flows construct the predicate; a later finite continuation must preserve
it rather than inferring regularity from its trajectory values alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology

/-- Forward and inverse regularity of a genuine partial map in the
unchanged quotient's actual matching atlas, on its exact open carriers. -/
def AlexanderSmoothPartialTransition {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)) : Prop :=
  letI : ChartedSpace (Boltzmann.Configuration d N)
    (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  ContMDiffOn (modelWithCornersSelf ℝ (Boltzmann.Configuration d N))
    (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤ e e.source ∧
  ContMDiffOn (modelWithCornersSelf ℝ (Boltzmann.Configuration d N))
    (modelWithCornersSelf ℝ (Boltzmann.Configuration d N)) ⊤ e.symm e.target

/-- Actual inversion exchanges precisely the displayed source and
target, preserving both proved regularity directions. -/
theorem AlexanderSmoothPartialTransition.symm
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (smooth : AlexanderSmoothPartialTransition hε e) :
    AlexanderSmoothPartialTransition hε e.symm := ⟨smooth.2, smooth.1⟩

/-- Finite composition preserves genuine forward and inverse
regularity on the exact intersection/preimage carriers, not on a larger
total extension of either partial map. -/
theorem AlexanderSmoothPartialTransition.trans
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {e f : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (first : AlexanderSmoothPartialTransition hε e)
    (second : AlexanderSmoothPartialTransition hε f) :
    AlexanderSmoothPartialTransition hε (e.trans f) := by
  letI : ChartedSpace (Boltzmann.Configuration d N)
    (AlexanderCollisionQuotient d N ε hε) := alexanderMatchingChartedSpace hε
  constructor
  · intro q member
    have sources : q ∈ e.source ∧ e q ∈ f.source := member
    have firstSmooth := first.1.contMDiffAt (e.open_source.mem_nhds sources.1)
    have secondSmooth := second.1.contMDiffAt (f.open_source.mem_nhds sources.2)
    exact (secondSmooth.comp q firstSmooth).contMDiffWithinAt
  · intro q member
    have targets : q ∈ f.target ∧ f.symm q ∈ e.target := member
    have firstSmooth := second.2.contMDiffAt (f.open_target.mem_nhds targets.1)
    have secondSmooth := first.2.contMDiffAt (e.open_target.mem_nhds targets.2)
    exact (secondSmooth.comp q firstSmooth).contMDiffWithinAt

/-- The literal chart-conjugated matching flow constructs this
two-sided regularity predicate without a supplied smoothness certificate. -/
theorem alexanderSmoothPartialTransition_matchingLocalFlow
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (witness : matchingChronologyDomain (d := d) ε (2 * δ) M) (s : ℝ) :
    AlexanderSmoothPartialTransition hε (matchingLocalFlow hε hδ M witness s) :=
  ⟨contMDiffOn_matchingLocalFlow hε hδ M witness s,
    contMDiffOn_matchingLocalFlow_symm hε hδ M witness s⟩

end Boltzmann.HardSphere
