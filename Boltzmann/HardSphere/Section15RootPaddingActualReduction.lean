module

public import Boltzmann.HardSphere.Section15RootPaddingActualState
public import Boltzmann.Molecule.Definition73AssembledGeneralReductionRoundTrip

/-!
# An actual original associated reduction of the padded component state

Source: arXiv:2408.07818v3, (5.96), Definitions 3.8 and 3.22, and
the literal absolute domain (7.5). The SAME finite history constructs
all local phases and event times. Both are shifted together by
(outputLayer - 1) tau, and the original general assembly theorem then
constructs the complete thirteen-field associated reduction.

The resulting trajectory is the actual assembly of these constructed
data, including freely moving missing-root spectators. It is not
asserted to be the unrestricted E trajectory of the padded system.
Identification with the selected molecule-prescribed flow, hence its
physical reduction indicator, remains a separate governing-law step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
noncomputable section
open Classical Boltzmann.Molecule
open scoped NNReal

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (queryBound : query ≤ (ell : ℝ≥0) * tau.1) (particle : Fin N)
  (outputLayer s : ℕ) (roots : s ≤ N)

local notation "padded" => regular.section15ActualRootPadding ell ellPositive tau queryBound
  particle outputLayer s
local notation "localState" => certificate.section15ActualRootPaddingState regular ell ellPositive
  tau queryBound particle outputLayer s roots
local notation "origin" => ((outputLayer : ℝ) - 1) * (tau.1 : ℝ)

/-- The original absolute coordinates shift phases AND event clocks,
while retaining all original edge and atom identities. -/
def section15ActualRootPaddingAbsoluteState :
    Definition73AllEdgeRealAssociatedVariables d (padded).data.incidence :=
  definition73AllEdgeClockOriginMeasurableEquiv origin (localState)

local notation "absoluteState" => certificate.section15ActualRootPaddingAbsoluteState regular ell
  ellPositive tau queryBound particle outputLayer s roots

theorem section15ActualRootPaddingAbsoluteState_regular (atom : (padded).data.incidence.Atom) :
    absoluteState ∈
      ((padded).wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon :=
  (((padded).wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet_clockOrigin_iff epsilon origin (localState)).mpr
      (certificate.section15ActualRootPaddingState_regular regular ell ellPositive tau queryBound
        particle outputLayer s roots atom)

/-- Literal (7.5), with local positivity derived from pointwise
noncollision at zero rather than from an AE assertion. -/
theorem section15ActualRootPaddingAbsoluteState_mem_domain
    (localBound : query ≤ tau.1) (noZero : ¬ HardSphere.CollisionAt epsilon certificate.trajectory 0) :
    (absoluteState).2 ∈ definition73RealAssociatedTimeDomain (padded).data.layers tau := by
  have domain := regular.section15ActualRootPaddingAbsoluteTime_mem_domain ell ellPositive tau
    queryBound localBound noZero particle outputLayer s
  simpa only [section15ActualRootPaddingAbsoluteState,
    definition73AllEdgeClockOriginMeasurableEquiv_apply,
    section15ActualRootPaddingState_time, add_comm] using domain

theorem section15ActualRootPaddingAbsoluteState_time_injective :
    Function.Injective (absoluteState).2 := by
  intro first second equal
  apply certificate.section15ActualRootPaddingState_time_injective regular ell ellPositive tau
    queryBound particle outputLayer s roots
  exact add_right_cancel equal

/-- Genuine associated reduction, not merely a regular-contact or Q
support statement. Every required field is constructed from this history. -/
def section15ActualRootPaddingAssociatedReduction
    (dimension : 2 ≤ d) (positiveDiameter : 0 < epsilon) (positiveOutputLayer : 1 ≤ outputLayer)
    (localBound : query ≤ tau.1) (noZero : ¬ HardSphere.CollisionAt epsilon certificate.trajectory 0)
    (labels : NormalizedLineLabeling (padded).data.incidence) :
    AssociatedTopologicalReduction (padded).data epsilon
      ((padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels (localState).1 (localState).2) tau.1 := by
  have reduction := (padded).wellFormed.definition73AssembledGeneralAssociatedReduction
    dimension positiveOutputLayer labels (padded).wellFormed.definition73AtomBranchPresentationFamily
    tau positiveDiameter (absoluteState)
    (certificate.section15ActualRootPaddingAbsoluteState_regular regular ell ellPositive tau
      queryBound particle outputLayer s roots)
    (certificate.section15ActualRootPaddingAbsoluteState_mem_domain regular ell ellPositive tau
      queryBound particle outputLayer s roots localBound noZero)
    (certificate.section15ActualRootPaddingAbsoluteState_time_injective regular ell ellPositive
      tau queryBound particle outputLayer s roots)
  change AssociatedTopologicalReduction (padded).data epsilon
    ((padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory labels
      ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm (absoluteState)).1
      ((definition73AllEdgeClockOriginMeasurableEquiv origin).symm (absoluteState)).2) tau.1 at reduction
  simpa only [section15ActualRootPaddingAbsoluteState, MeasurableEquiv.symm_apply_apply] using reduction

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
