module

public import Boltzmann.HardSphere.AlexanderLinearExceptionalTopology
public import Boltzmann.HardSphere.AlexanderLocalWordTopology
public import Boltzmann.HardSphere.AlexanderConcreteRegularSet
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Baire.Lemmas

/-!
# The actual dynamical exceptional set is meagre

The exact real-time linear bad sets are sigma-compact, as is their
countable union of local rational-word pullbacks on the true branch
domains. Their already proved nullity, together with positivity of the
project's actual configuration volume on nonempty open sets, makes the
exceptional set meagre. Thus its ambient complement is genuinely residual,
G-delta and dense, not merely conull.

These are statements about the existing ambient exceptional set. They
do not identify its complement with the actual past-complete invariant
carrier, nor assert residuality in the ordinary collision quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Set
open Boltzmann.Kinetic
open scoped Topology

/-- Every actual rational primitive has an open domain. The free domain
is the existing unrestricted one; collision domains retain their literal
geometric inequalities and unordered label choice. -/
theorem isOpen_alexanderConcreteBranchDomain
    {d N : ℕ} (ε : ℝ) (b : AlexanderCollisionChoice N) (q : ℚ) :
    IsOpen (alexanderConcreteBranchDomain (d := d) ε b q) := by
  cases b with
  | none => exact isOpen_univ
  | some p => exact isOpen_oneCollisionDomain ε (q : ℝ) p.1.1 p.1.2

/-- Continuity is on the actual primitive domain, without requiring a
global continuous extension of the collision branch. -/
theorem continuousOn_alexanderConcreteBranch
    {d N : ℕ} (ε : ℝ) (b : AlexanderCollisionChoice N) (q : ℚ) :
    ContinuousOn (alexanderConcreteBranch (d := d) ε b q)
      (alexanderConcreteBranchDomain ε b q) := by
  cases b with
  | none =>
      apply Continuous.continuousOn
      change Continuous (configurationFreeTransport (d := d) (N := N) (q : ℝ))
      unfold configurationFreeTransport freeTransport
      fun_prop
  | some p => exact continuousOn_oneCollisionBranch ε (q : ℝ) p.1.1 p.1.2

/-- The existing dynamical exceptional carrier is sigma-compact for every
real diameter. The proof keeps its actual state-dependent local words. -/
theorem isSigmaCompact_alexanderDynamicalExceptionalSet
    (d N : ℕ) (ε : ℝ) :
    IsSigmaCompact (alexanderDynamicalExceptionalSet d N ε) := by
  exact isSigmaCompact_alexanderLocalExceptionalSet
    (alexanderConcreteBranchDomain ε) (alexanderConcreteBranch ε)
    (isOpen_alexanderConcreteBranchDomain ε)
    (continuousOn_alexanderConcreteBranch ε)
    (isSigmaCompact_alexanderLinearExceptionalSet d N ε)

/-- Positive diameter supplies the existing nullity theorem. Combining
it with sigma-compactness proves actual meagreness; neither a dimension
lower bound nor a trajectory-realization assumption is required. -/
theorem isMeagre_alexanderDynamicalExceptionalSet
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsMeagre (alexanderDynamicalExceptionalSet d N ε) := by
  letI := configurationVolume_isAddHaarMeasure d N
  exact IsMeagre.of_isSigmaCompact_null
    (isSigmaCompact_alexanderDynamicalExceptionalSet d N ε)
    (volume_alexanderDynamicalExceptionalSet hε)

/-- The literal complement is a countable intersection of ambient open
sets. This topological regularity does not require positive diameter. -/
theorem isGδ_compl_alexanderDynamicalExceptionalSet
    (d N : ℕ) (ε : ℝ) :
    IsGδ (alexanderDynamicalExceptionalSet d N ε)ᶜ := by
  obtain ⟨K, compact, cover⟩ := isSigmaCompact_alexanderDynamicalExceptionalSet d N ε
  rw [← cover, compl_iUnion]
  exact IsGδ.iInter_of_isOpen (fun n => (compact n).isClosed.isOpen_compl)

/-- Residuality of the ambient good set follows from actual meagreness,
not from its independent full-measure theorem. -/
theorem compl_alexanderDynamicalExceptionalSet_mem_residual
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (alexanderDynamicalExceptionalSet d N ε)ᶜ ∈
      residual (Boltzmann.Configuration d N) :=
  isMeagre_alexanderDynamicalExceptionalSet hε

/-- The actual ambient good set is dense by the Baire theorem and its
proved residuality. No physical claim is made for overlapping states. -/
theorem dense_compl_alexanderDynamicalExceptionalSet
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Dense (alexanderDynamicalExceptionalSet d N ε)ᶜ :=
  dense_of_mem_residual (compl_alexanderDynamicalExceptionalSet_mem_residual hε)

end Boltzmann.HardSphere
