module

public import Boltzmann.HardSphere.Section15RootPaddingActualInitial
public import Boltzmann.Molecule.Section15PrescribedAssembledCertificate
public import Boltzmann.Molecule.Section15PrescribedReplayReconciliation
public import Boltzmann.Molecule.Section15WordComponentTopClause
public import Boltzmann.Molecule.Definition73PhysicalLabeledReductionExistence

/-!
# The original bad-history component is a prescribed physical source

For the source construction in (5.96), the existing root padding retains
the original component, its actual event clocks and every missing root's
initial phase. Its complete associated reduction is already constructed.
Here its assembled trajectory is proved to solve the existing prescribed
history rule, with the literal original restricted initial configuration.
The Chapter 5 replay rule is the same rule by the published reconciliation.

No prescribed certificate, governing-law test, phase matching or source
indicator is assumed. This is the physical governing-law step for the
full exceptional source, not the molecular sum or a quantitative rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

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
local notation "state" => certificate.section15ActualRootPaddingState regular ell ellPositive
  tau queryBound particle outputLayer s roots
local notation "absoluteState" => certificate.section15ActualRootPaddingAbsoluteState regular ell
  ellPositive tau queryBound particle outputLayer s roots

private theorem padded_allC : (padded).data.IsCMolecule := by
  apply section15RootPadding_allC
  exact section15WordComponent_allC _ _ _ _ _ _ _ _

/-- The same padded actual history, including the original empty-root
phases, is a genuine global solution of the computed prescribed rule. -/
def section6ActualRootPaddingPrescribedCertificate
    (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (positiveOutputLayer : 1 ≤ outputLayer) (localBound : query ≤ tau.1)
    (noZero : ¬ HardSphere.CollisionAt epsilon certificate.trajectory 0)
    (labels : NormalizedLineLabeling (padded).data.incidence) :
    ModifiedDynamicsCertificate epsilon (section15PrescribedHistoryGoverning labels)
      (fun internal => initial (certificate.section15ActualRootPaddingParticle regular ell
        ellPositive tau queryBound particle outputLayer s roots (labels.symm internal))) := by
  have positiveLowest : 1 ≤ (padded).data.layers.bounds.ellLo := positiveOutputLayer
  have lowest : (padded).data.layers.bounds.ellLo = outputLayer := rfl
  let original := (padded).wellFormed.section15PrescribedAssembledCertificate
    dimension positiveLowest labels (padded).wellFormed.definition73AtomBranchPresentationFamily
    tau positive (absoluteState)
    (padded_allC certificate regular ell ellPositive tau queryBound particle outputLayer s)
    (certificate.section15ActualRootPaddingAbsoluteState_regular regular ell ellPositive tau
      queryBound particle outputLayer s roots)
    (certificate.section15ActualRootPaddingAbsoluteState_mem_domain regular ell ellPositive tau
      queryBound particle outputLayer s roots localBound noZero)
    (certificate.section15ActualRootPaddingAbsoluteState_time_injective regular ell ellPositive
      tau queryBound particle outputLayer s roots)
  have initialRead := certificate.section15ActualRootPaddingAssembled_initial regular ell ellPositive
    tau queryBound particle outputLayer s roots labels
  have sameTrajectory : original.trajectory =
      (padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels (state).1 (state).2 := by
    simp only [original, MoleculeData.WellFormed.section15PrescribedAssembledCertificate,
      lowest, section15ActualRootPaddingAbsoluteState, MeasurableEquiv.symm_apply_apply]
  refine
    { dimension_at_least_two := dimension
      diameter_positive := positive
      trajectory := (padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels (state).1 (state).2
      admissible := sameTrajectory ▸ original.admissible
      initial := initialRead
      collision_iff_enabled := ?_
      freeFlight := ?_ }
  · simpa only [sameTrajectory] using original.collision_iff_enabled
  · simpa only [sameTrajectory] using original.freeFlight

/-- The certified trajectory is the already constructed original-state
assembly. No chosen continuation or different initial configuration occurs. -/
theorem section6ActualRootPaddingPrescribedCertificate_trajectory
    (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (positiveOutputLayer : 1 ≤ outputLayer) (localBound : query ≤ tau.1)
    (noZero : ¬ HardSphere.CollisionAt epsilon certificate.trajectory 0)
    (labels : NormalizedLineLabeling (padded).data.incidence) :
    (certificate.section6ActualRootPaddingPrescribedCertificate regular ell ellPositive tau
      queryBound particle outputLayer s roots dimension positive positiveOutputLayer localBound noZero
      labels).trajectory =
      (padded).wellFormed.linePathWellFormed.definition73AssembledTrajectory
        labels (state).1 (state).2 := by
  rfl

/-- The actual retained initial coordinates belong to the original
labeled-reduction source whose joint measure already has the physical
initial-volume pushforward. All original root spectators are retained. -/
theorem section6ActualRootPaddingInitial_mem_physicalLabeledSource
    (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (positiveOutputLayer : 1 ≤ outputLayer) (localBound : query ≤ tau.1)
    (noZero : ¬ HardSphere.CollisionAt epsilon certificate.trajectory 0)
    (labels : NormalizedLineLabeling (padded).data.incidence) :
    (fun internal => initial (certificate.section15ActualRootPaddingParticle regular ell
      ellPositive tau queryBound particle outputLayer s roots (labels.symm internal))) ∈
      definition73PhysicalLabeledReductionTimeSet (padded).data epsilon tau labels
        (definition73RealAssociatedTimeDomain (padded).data.layers tau) := by
  have regularState := certificate.section15ActualRootPaddingAbsoluteState_regular regular ell
    ellPositive tau queryBound particle outputLayer s roots
  have domain := certificate.section15ActualRootPaddingAbsoluteState_mem_domain regular ell
    ellPositive tau queryBound particle outputLayer s roots localBound noZero
  have injective := certificate.section15ActualRootPaddingAbsoluteState_time_injective regular ell
    ellPositive tau queryBound particle outputLayer s roots
  have positiveLowest : 1 ≤ (padded).data.layers.bounds.ellLo := positiveOutputLayer
  have lowest : (padded).data.layers.bounds.ellLo = outputLayer := rfl
  let reduction := (padded).wellFormed.definition73AssembledGeneralAssociatedReduction
    dimension positiveLowest labels (padded).wellFormed.definition73AtomBranchPresentationFamily
    tau positive (absoluteState) regularState domain injective
  refine ⟨_, reduction, ?_, ?_, ?_⟩
  · simpa only [lowest, section15ActualRootPaddingAbsoluteState,
      MeasurableEquiv.symm_apply_apply] using
      certificate.section15ActualRootPaddingAssembled_initial regular ell ellPositive tau
        queryBound particle outputLayer s roots labels
  · exact (padded).wellFormed.definition73AssembledGeneralAssociatedReduction_lineParticleEquiv
      dimension positiveLowest labels _ tau positive (absoluteState) regularState domain injective
  · rw [(padded).wellFormed.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
      dimension positiveLowest labels _ tau positive (absoluteState) regularState domain injective]
    exact domain

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
