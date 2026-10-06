module

public import Boltzmann.Estimates.Prop1217ActualFarProfileSplitting

/-!
# Exact original integral decomposition for the actual far profiles

The classifier and its measurability are constructed from the actual OWN
endpoint distances. Its cells preserve the literal native far identities,
and the existing original signed integral theorem gives branch L1 and the
exact scaled finite sum for this concrete splitting. This is the far-profile
partition, not yet the full cutting algorithm's piecewise integral bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10

/-- A profile cell fixes exactly the original native far identities. -/
theorem q1217_actual_far_part_iff_native (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (code : Fin (q1217ActualFarSplitting M lowest A candidate d D.eps).numCases) :
    (q1217ActualFarSplitting M lowest A candidate d D.eps).Part code ((fun e => (D.x e, D.v e)), D.t) ↔
      q1217ActualFreeFarEffectiveEdges M lowest A closed candidate D = (Fintype.equivFin _).symm code := by
  change Fintype.equivFin _ (q1217ActualFarProfile M lowest A candidate D.eps
    ((fun e => (D.x e, D.v e)), D.t)) = code ↔ _
  rw [(Fintype.equivFin _).apply_eq_iff_eq_symm_apply, q1217_actual_far_profile_eq]

/-- The actual measurable far-profile classifier supplies the exact
original signed integral partition, including integrability of all parts. -/
theorem q1217_actual_far_profile_integral_partition
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) (d : ℕ)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (tau : PositiveLayerWidth)
    (centers : M.data.incidence.Edge → Position d) (R B : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M.data.incidence → ℝ)
    (measurableQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau ∧
      (∀ edge : M.data.incidence.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R))
    :
    let splitting := q1217ActualFarSplitting M lowest A candidate d epsilon
    Integrable Q (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      (∀ j : Fin splitting.numCases,
        Integrable ({state | splitting.Part j state}.indicator Q)
          (schedule.definition73ScheduledRegularJointMeasure presentations epsilon)) ∧
      ((∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j : Fin splitting.numCases, ∫ state,
          {state | splitting.Part j state}.indicator Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
      definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
        (∫ state, Q state
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∑ j : Fin splitting.numCases, definition73AssociatedEpsilonFactor d M.data.incidence epsilon *
          (∫ state, {state | splitting.Part j state}.indicator Q state
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) := by
  intro splitting
  exact OriginalSplittingIntegralSemantics.integrable_and_scaled_integral_eq_sum_parts
    d M.data.incidence schedule M.wellFormed.linePathWellFormed presentations epsilon
      M.data.layers tau centers R B Q measurableQ bound support splitting
      (q1217_actual_far_splitting_measurable M lowest A candidate d epsilon)

end Boltzmann.HardSphere
