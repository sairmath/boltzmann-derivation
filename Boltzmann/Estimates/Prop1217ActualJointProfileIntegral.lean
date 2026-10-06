module

public import Boltzmann.Estimates.Prop1217ActualJointProfileSplitting

/-!
# Original signed integral decomposition with quantitative profile cost

Apply the original signed integral semantics to the actual joint good/far
classifier. Its measurability is proved and its number of cells has the
explicit exponential atom-plus-support bound. This provides actual branch
L1 and exact scaled summation on the unchanged source measure. Integrating
the cutting factors and uniform existential good witnesses remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- The concrete joint good/far classifier supplies the exact
original signed integral partition, including integrability of all parts. -/
theorem q1217_actual_joint_profile_integral_partition
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth)
    (centers : M.data.incidence.Edge → Position d) (R B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau ∧
      (∀ edge : M.data.incidence.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R))
    :
    let splitting := q1217ActualJointSplitting M lowest A candidate D T
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations D.eps) ∧
      (∀ j : Fin splitting.numCases,
        Integrable ({state | splitting.Part j state}.indicator Q)
          (schedule.definition73ScheduledRegularJointMeasure presentations D.eps)) ∧
      ((∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) =
        ∑ j : Fin splitting.numCases, ∫ state,
          {state | splitting.Part j state}.indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) ∧
      definition73AssociatedEpsilonFactor d M.data.incidence D.eps *
        (∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) =
        ∑ j : Fin splitting.numCases, definition73AssociatedEpsilonFactor d M.data.incidence D.eps *
          (∫ state, {state | splitting.Part j state}.indicator Q state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) := by
  intro splitting
  exact OriginalSplittingIntegralSemantics.integrable_and_scaled_integral_eq_sum_parts
    d M.data.incidence schedule M.wellFormed.linePathWellFormed presentations D.eps
      M.data.layers tau centers R B Q measurableQ bound support splitting
      (q1217_actual_joint_splitting_measurable M lowest A candidate D T)


end Boltzmann.HardSphere
