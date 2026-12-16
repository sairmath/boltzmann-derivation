module

public import Boltzmann.Molecule.Cutting.Section15ComponentNativeSource
public import Boltzmann.Molecule.Cutting.Section15FinalNativePartition
public import Boltzmann.Molecule.Cutting.Section15FinalInputTimeOrder

/-!
# Original literal-input cutting on one actual component of the ambient history

Source: Proposition 15.1, (7.5)--(7.8), and complete-component restriction.
The final client constructs every native cell gain using the same original
ambient E certificate. The literal target Q is exactly its existing full
equation-(7.8) input, with printed-minus shift and exact link factor, followed
by the existing real-time zero extension. Its integrated carrier and every
actual common-source reader remain those of this canonical component.

The conditional assembly lemma only composes already proved cell gains;
neither the actual component client nor its literal specialization takes
such gains as an assumption. No target reduction, target E certificate,
ambient connectedness, or source-support time-order premise is introduced
by the literal client. This does not identify the restricted input with a
factor in (3.20), construct a top-layer window, or discard spectator roots.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule RawIncidence ComponentRestrictionConstruction
open scoped NNReal
noncomputable section
open Classical

/-- Conditional composition only: exact finite splitting and simultaneous
tree choice from actual gains on the SAME literal reader-image cells. -/
theorem section15NativeInputCutting_of_cell_gains
    (source : MoleculeData) (wf : source.WellFormed) (d : ℕ) (epsilon : ℝ)
    (full : source.incidence.IsFull) (orientation : source.incidence.BondOrientationWellFormed)
    (Q : Definition73RealAssociatedVariables d source.incidence → ℝ)
    (measurable : Measurable Q) (Cstar : ℝ)
    (logLarge : 1 ≤ |Real.log epsilon|) (exponent : 0 ≤ Cstar)
    (gains : ∀ profile : source.incidence.Section15CombinedProfile orientation,
      Section15NativeCellGain source d epsilon
        ((source.incidence.toyFullRealAssociatedReaderEquiv full d) ''
          Function.support (source.incidence.section15FinalInputCellPartition
            full orientation d epsilon Q profile))) :
    Section15NativeInputCutting source d epsilon full orientation Q Cstar := by
  dsimp only [Section15NativeInputCutting]
  have executions := gains
  simp only [Section15NativeCellGain] at executions
  choose inventories trees leaves noEmpty classification gain using executions
  refine ⟨source.incidence.section15FinalInputCellPartition_sum full orientation d epsilon Q,
    source.incidence.section15FinalInputCellPartition_sum full orientation d epsilon (fun _ => 1),
    source.incidence.section15FinalInputCellPartition_pairwise_support_disjoint
      full orientation d epsilon Q,
    source.incidence.section15FinalInputCellPartition_iUnion_support full orientation d epsilon Q,
    source.incidence.section15FinalInputCellPartition_measurable
      full orientation d epsilon Q measurable,
    source.incidence.section15FinalCellPartition_log_budget orientation wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts epsilon Cstar logLarge exponent,
    inventories, trees, ?_⟩
  intro profile
  exact ⟨leaves profile, noEmpty profile, classification profile, gain profile⟩

section Component
variable {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N} {tau terminal : ℝ≥0}
  (view : Definition43PositiveCMoleculePrefixView N)
  (reduction : PrescribedTopologicalReduction view.data epsilon trajectory tau terminal)
  (labels : Definition43PositiveParticleLabelAgreement view reduction)
  {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
  (sameTrajectory : certificate.trajectory = trajectory) (input : SubintervalSubsystemBFKInput)
  (full : view.data.incidence.IsFull) (component : view.data.incidence.MoleculeComponent)

local notation "target" => componentRestrictionData view.data view.wellFormed (Singleton.singleton component)
local notation "actual" => canonicalComponentRestrictionRealization view.wellFormed (Singleton.singleton component)
local notation "targetFull" => section15Component_full view.wellFormed (Singleton.singleton component) full

include view reduction labels certificate sameTrajectory input full component

/-- All actual component cells and cutting trees are constructed from the
unchanged ambient history. Q is not replaced by an arbitrary all-edge input. -/
theorem section15ComponentNativeInputPartition
    (Q : Definition73RealAssociatedVariables d (target).incidence → ℝ)
    (measurable : Measurable Q)
    (ordered : ∀ z ∈ Function.support Q, ∀ a b, (target).incidence.Parent a b → z.2 b ≤ z.2 a)
    (Gamma : ℕ)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < Gamma)
    (rankWindow : (Gamma : ℤ) <
        (target).incidence.recollisionNumber (actual).targetWellFormed.bondOrientation Finset.univ ∧
      (target).incidence.recollisionNumber (actual).targetWellFormed.bondOrientation Finset.univ ≤
        2 * (Gamma : ℤ))
    (Cstar : ℝ) (logLarge : 1 ≤ |Real.log epsilon|) (exponent : 0 ≤ Cstar) :
    Section15NativeInputCutting target d epsilon targetFull
      (actual).targetWellFormed.bondOrientation Q Cstar := by
  apply section15NativeInputCutting_of_cell_gains target (actual).targetWellFormed d epsilon
    targetFull (actual).targetWellFormed.bondOrientation Q measurable Cstar logLarge exponent
  intro profile
  have contained : ((target).incidence.toyFullRealAssociatedReaderEquiv targetFull d) ''
      Function.support ((target).incidence.section15FinalInputCellPartition targetFull
        (actual).targetWellFormed.bondOrientation d epsilon Q profile) ⊆
      (target).incidence.section15CombinedCell (actual).targetWellFormed.bondOrientation
        d epsilon profile := by
    rw [(target).incidence.section15FinalInputCellPartition_reader_support]
    exact Set.inter_subset_right
  have branchOrder := (target).incidence.section15FinalInputCellPartition_reader_ordered
    targetFull (actual).targetWellFormed.bondOrientation d epsilon Q ordered profile
  exact section15ComponentNativeSource_of_gamma view reduction labels certificate sameTrajectory input
    full component (actual).targetWellFormed.bondOrientation profile _ contained branchOrder
    Gamma gammaLarge rankWindow

end Component

/-- Literal Q7.8 on the actual single component. Fullness, NoTwo, native
connectedness, first-layer positivity and support order are all derived;
only the original ambient physical realization is used for collision bounds. -/
theorem section15ComponentLiteralInputPartition
    {d N : ℕ} {trajectory : RawTrajectory d N} {terminal : ℝ≥0}
    (parameters : Proposition325Parameters)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data parameters.epsilon trajectory
      parameters.tau.1 terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {initial : Configuration d N}
    (certificate : ExtendedDynamicsCertificate parameters.epsilon initial)
    (sameTrajectory : certificate.trajectory = trajectory) (input : SubintervalSubsystemBFKInput)
    (full : view.data.incidence.IsFull) (component : view.data.incidence.MoleculeComponent)
    (lineLabels : NormalizedLineLabeling
      (componentRestrictionData view.data view.wellFormed {component}).incidence)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (canonicalComponentRestrictionRealization view.wellFormed {component}).targetWellFormed
      lineLabels parameters.epsilon)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) <
      parameters.Gamma)
    (rankWindow : (parameters.Gamma : ℤ) <
        (componentRestrictionData view.data view.wellFormed {component}).incidence.recollisionNumber
          (canonicalComponentRestrictionRealization view.wellFormed {component}).targetWellFormed.bondOrientation
          Finset.univ ∧
      (componentRestrictionData view.data view.wellFormed {component}).incidence.recollisionNumber
        (canonicalComponentRestrictionRealization view.wellFormed {component}).targetWellFormed.bondOrientation
        Finset.univ ≤ 2 * (parameters.Gamma : ℤ)) :
    let target := componentRestrictionData view.data view.wellFormed {component}
    let actual := canonicalComponentRestrictionRealization view.wellFormed {component}
    let targetFull := section15Component_full view.wellFormed {component} full
    Section15NativeInputCutting target d parameters.epsilon targetFull (actual).targetWellFormed.bondOrientation
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input targetFull
          (by change 1 ≤ view.data.layers.bounds.ellLo; rw [reduction.firstLayer_eq_one])
          lineLabels parameters.tau fA initialLinks)) parameters.Cstar := by
  dsimp only
  let target := componentRestrictionData view.data view.wellFormed {component}
  have targetFull := section15Component_full view.wellFormed {component} full
  have positive : 1 ≤ (target).layers.bounds.ellLo := by
    change 1 ≤ view.data.layers.bounds.ellLo
    rw [reduction.firstLayer_eq_one]
  have measurable := measurable_definition73RealTimeZeroExtension
    (measurable_definition73FullLiteralEquation78Input targetFull positive
      lineLabels parameters.tau fA initialLinks)
  have ordered := section15FinalLiteralInput_ordered targetFull positive
    lineLabels parameters.tau fA initialLinks
  have positiveCap : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  exact section15ComponentNativeInputPartition view reduction labels certificate sameTrajectory input
    full component _ measurable ordered parameters.Gamma gammaLarge rankWindow parameters.Cstar
    (positiveCap.trans parameters.A_terminal_cast_le_log) parameters.Cstar_positive.le

end
end Boltzmann.HardSphere.Section15
