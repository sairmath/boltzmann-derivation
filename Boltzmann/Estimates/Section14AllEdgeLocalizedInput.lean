module

public import Boltzmann.Molecule.Section14AllEdgeSpatialSupport
public import Boltzmann.Estimates.Section14RegularizedDensityIdentity

/-!
# Actual localized inputs with global all-edge spatial support

For the Section 14.3 cut-subcase estimates, intersect each constructed
all-bottom piece with its proved all-edge balls. The resulting measurable
input is pointwise smaller, satisfies global all-edge spatial support,
and gives EXACTLY the same actual regularized density at every phase.
Thus the original Gaussian and coefficient budgets remain available.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory RetainedFixedTopDisintegration Kinetic
open scoped ENNReal
noncomputable section

private theorem measurable_all_edge_ball {M : RawIncidence} {d : ℕ}
    (centers : M.Edge → Position d) (radius : ℝ) :
    MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun edge => measurableSet_le (by fun_prop) measurable_const)

private theorem localized_input_all_edges {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (layer : ℕ) (singleLayer : ∀ atom, (data.layers.atomLayer atom).1 = layer)
    {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed) (spatialRadius : ℝ)
    (centers : data.incidence.BottomEnd → Position d)
    (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableQ : Measurable q)
    (support : ∀ state, q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) :
    ∃ qLocal : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
      Measurable qLocal ∧ (∀ state, qLocal state ≤ q state) ∧
      (∀ state, qLocal state ≠ 0 →
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : data.incidence.Edge,
          ‖(state.1 edge).1 - centers (wf.lineEndWellFormed.bottomEndOf
            (data.incidence.lineOfEdge edge))‖ ≤
          (data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius) ∧
      ∀ fixed : FixedTopPhase d data.incidence,
        (∫⁻ state, qLocal state ∂retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed) =
          ∫⁻ state, q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed := by
  let region : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) := {state |
    ∀ edge : data.incidence.Edge,
      ‖(state.1 edge).1 - centers (wf.lineEndWellFormed.bottomEndOf (data.incidence.lineOfEdge edge))‖ ≤
      (data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius}
  have measurableRegion : MeasurableSet region := measurable_all_edge_ball _ _
  let qLocal := region.indicator q
  have measurableLocal : Measurable qLocal := measurableQ.indicator measurableRegion
  have dominated (state) : qLocal state ≤ q state := by
    by_cases member : state ∈ region
    · exact (Set.indicator_of_mem member q).le
    · rw [show qLocal state = 0 from Set.indicator_of_notMem member q]
      exact zero_le
  refine ⟨qLocal, measurableLocal, dominated, ?_, ?_⟩
  · intro state nonzero
    have originalNonzero : q state ≠ 0 := ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr nonzero) (dominated state))
    have member : state ∈ region := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside q)
    exact ⟨(support state originalNonzero).1, (support state originalNonzero).2.1, member⟩
  · intro fixed
    apply lintegral_congr_ae
    filter_upwards [section14_ae_all_edge_spatial_support data wf schedule presentations positive
      fixed tau layer singleLayer nonnegativeSpeed spatialRadius centers q support] with state bounded
    by_cases nonzero : q state = 0
    · by_cases member : state ∈ region
      · exact Set.indicator_of_mem member q
      · rw [show qLocal state = 0 from Set.indicator_of_notMem member q, nonzero]
    · exact Set.indicator_of_mem (show state ∈ region from bounded nonzero) q

namespace LabeledMolecule
variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- Every actual localized piece can be restricted to its derived all-edge
balls without changing any fixed-phase regularized output. -/
theorem section14_localized_input_all_edge_support {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (layer : ℕ) (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {speed : ℝ} (nonnegativeSpeed : 0 ≤ speed) (spatialRadius : ℝ)
    (centers : (B).data.incidence.BottomEnd → Position d)
    (q : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable q)
    (support : ∀ state, q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ edge : (B).data.incidence.BottomEnd, ‖(state.1 edge.1).1 - centers edge‖ ≤ spatialRadius) :
    ∃ qLocal : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞,
      Measurable qLocal ∧ (∀ state, qLocal state ≤ q state) ∧
      (∀ state, qLocal state ≠ 0 →
        state.2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
        (∀ edge, ‖(state.1 edge).2‖ ≤ speed) ∧
        ∀ edge : (B).data.incidence.Edge,
          ‖(state.1 edge).1 - centers ((B).wellFormed.lineEndWellFormed.bottomEndOf
            ((B).data.incidence.lineOfEdge edge))‖ ≤
          (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius) ∧
      ∀ query : ℝ, ∀ phase : PhasePoint d,
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query qLocal phase =
          M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query q phase := by
  obtain ⟨qLocal, measurableLocal, dominated, localized, same⟩ := localized_input_all_edges
    (B).data (B).wellFormed schedule presentations positive tau layer singleLayer nonnegativeSpeed
    spatialRadius centers q measurableQ support
  refine ⟨qLocal, measurableLocal, dominated, localized, ?_⟩
  intro query phase
  rw [M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom schedule presentations
    positive query qLocal measurableLocal phase,
    M.section14RegularizedRetainedDensity_eq_original uniqueRoot connected hasAtom schedule presentations
    positive query q measurableQ phase, same]

end LabeledMolecule
end
end Boltzmann.Molecule
