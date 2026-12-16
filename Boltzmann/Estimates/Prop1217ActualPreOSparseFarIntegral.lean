module

public import Boltzmann.Estimates.Prop1217ActualPreOSparseFarSplitting

/-!
# Exact sparse/far integral partition on the original pre-O measure

The actual native classifier is pulled back along the SAME prefix while
the domain, scheduled regular measure, epsilon factor and test Q remain
those of the original pre-O molecule. Measurability gives branch L1 and
exact signed/scaled summation. Every code is retained: an empty original
cell has zero signed and scaled integral. Actual physical Q/support and
the componentwise analytic bound still require downstream connection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- The actual sparse original-witness and far classifier supplies the exact
original signed integral partition, including integrability of all parts. -/
theorem q1217_actual_preO_sparse_far_integral_partition
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (lowest : N.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ)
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
    let splitting := q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k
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
      (q1217_actual_preO_sparse_far_measurable M N trace lowest A candidate D T k)


/-- An empty original-domain cell contributes exactly zero to the
unchanged signed and epsilon-scaled integral, without deleting its code. -/
theorem q1217_actual_preO_sparse_far_empty_integral
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (lowest : N.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ)
    (index : Fin (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).numCases)
    (empty : ¬ ∃ state,
      (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).Part index state) :
    let cell := {state | (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).Part index state}
    (∫ state, cell.indicator Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) = 0 ∧
      definition73AssociatedEpsilonFactor d M.data.incidence D.eps *
        (∫ state, cell.indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations D.eps) = 0 := by
  intro cell
  have cellEmpty : cell = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun state part => empty ⟨state, part⟩)
  simp only [cellEmpty, Set.indicator_empty, integral_zero, mul_zero, and_self]

end Boltzmann.HardSphere
