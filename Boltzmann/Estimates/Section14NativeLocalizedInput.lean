module

public import Boltzmann.Estimates.Section14AllEdgeLocalizedInput
public import Boltzmann.Molecule.Section14RootSegmentLocalizedInput

/-!
# Actual native tests for the Section 14 localized pieces

The pieces already constructed from the literal mixed input provide every
premise here. Original line displacement supplies all original edge balls;
Point 4's literal copy transfers them to every native split edge. The
resulting measurable test has global native position/velocity support and
keeps the original strict clock domain through recovery. Its normalized
native integral is the same actual density at every observation phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration Kinetic
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- The actual localized input has a measurable native representative with
all split-edge balls and the same original normalized density everywhere. -/
theorem section14_localized_native_input {d : ℕ}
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
    ∃ qNative : Definition73AllEdgeRealAssociatedVariables d (Section14RootSegment.incidence (Root)) → ℝ≥0∞,
      Measurable qNative ∧ (∀ state, qNative state ≤ q (Section14RootSegment.stateRecover (Root) state)) ∧
      (∀ state, qNative state ≠ 0 →
        (Section14RootSegment.stateRecover (Root) state).2 ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧
        ∀ edge : (Section14RootSegment.incidence (Root)).Edge,
          ‖(state.1 edge).1 - centers ((B).wellFormed.lineEndWellFormed.bottomEndOf ((B).data.incidence.lineOfEdge
            (Section14RootSegment.originalEdge (Root) ((Section14RootSegment.edgeNaming (Root)).symm edge))))‖ ≤
            (M.data.incidence.atomCount : ℝ) * (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius ∧
          ‖(state.1 edge).2‖ ≤ speed) ∧
      ∀ query : ℝ, ∀ phase : PhasePoint d,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) *
          (∫⁻ state, qNative state ∂retainedFixedTopKernel (Section14RootSegment.schedule (Root) schedule)
            (Section14RootSegment.incidence_linePathWellFormed (Root) (B).wellFormed.linePathWellFormed
              (B).wellFormed.parentAcyclic) (Section14RootSegment.presentations (Root) presentations)
            epsilon (fun _ => freeTransport (-query) phase)) =
        M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query q phase := by
  obtain ⟨qLocal, measurableLocal, dominated, localized, sameDensity⟩ :=
    M.section14_localized_input_all_edge_support uniqueRoot connected hasAtom schedule presentations positive tau
      layer singleLayer nonnegativeSpeed spatialRadius centers q measurableQ support
  let edgeCenters := fun edge : (B).data.incidence.Edge =>
    centers ((B).wellFormed.lineEndWellFormed.bottomEndOf ((B).data.incidence.lineOfEdge edge))
  let radius := (M.data.incidence.atomCount : ℝ) *
    (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * speed) + spatialRadius
  obtain ⟨qNative, measurableNative, nativeDominated, nativeSupport, integral⟩ :=
    Section14RootSegment.localized_input_native_support (Root) schedule (B).wellFormed.linePathWellFormed
      (B).wellFormed.parentAcyclic (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom)
      presentations positive edgeCenters radius speed qLocal measurableLocal
      (fun state nonzero edge => ⟨(localized state nonzero).2.2 edge, (localized state nonzero).2.1 edge⟩)
  have originalDominated (state) : qNative state ≤ q (Section14RootSegment.stateRecover (Root) state) :=
    (nativeDominated state).trans (dominated _)
  refine ⟨qNative, measurableNative, originalDominated, ?_, ?_⟩
  · intro state nonzero
    have inputNonzero : q (Section14RootSegment.stateRecover (Root) state) ≠ 0 :=
      ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr nonzero) (originalDominated state))
    exact ⟨(support _ inputNonzero).1, nativeSupport state nonzero⟩
  · intro query phase
    calc
      _ = M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule presentations epsilon query qLocal phase :=
        congrArg (fun value => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon) * value)
          (integral (fun _ => freeTransport (-query) phase))
      _ = _ := sameDensity query phase

end
end Boltzmann.Molecule.LabeledMolecule
