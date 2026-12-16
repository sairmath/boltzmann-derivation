module

public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource
public import Boltzmann.Molecule.Section14RootSegmentInput
public import Boltzmann.Molecule.Section14OriginalTreeSpatialSupport

/-!
# Original spatial localization on the actual regularized Section 14 law

Point 2 keeps the original localized input after Point 4. The actual native
recovery identity transfers the original line-displacement support bound
to that integral, retaining the original strict D and velocity cutoff.
The original support theorem requires no tree or recollision-zero premise;
none is added here. The later pointwise cutting estimate remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- The actual regularized integral vanishes outside the original root
ball for every root phase, with no regularity or support premise on its
output measure. All cutoff and domain conditions concern its original Q. -/
theorem section14_regularized_zero_outside_spatial_ball {d : ℕ}
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (z : PhasePoint d)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {R : ℝ} (nonnegativeR : 0 ≤ R) (query spatialRadius : ℝ) (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (Boundary).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q)
    (supported : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (Boundary).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
      ‖(state.1 ((Boundary).wellFormed.lineEndWellFormed.bottomEndOf
        (M.section14RootLine uniqueRoot)).1).1 - center‖ ≤ spatialRadius)
    (outside : (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R + spatialRadius <
      ‖(Kinetic.freeTransport query z).1 - center‖) :
    (∫⁻ state, Q (Section14RootSegment.stateRecover Root state)
      ∂retainedFixedTopKernel (Section14RootSegment.schedule Root originalSchedule)
        (Section14RootSegment.incidence_linePathWellFormed Root
          (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic)
        (Section14RootSegment.presentations Root original) epsilon (fun _ => z)) = 0 := by
  have recovery := Section14RootSegment.retainedFixedTopKernel_map_recover Root originalSchedule
    (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) original positive (fun _ => z)
  have integralEq := lintegral_map (μ := retainedFixedTopKernel
    (Section14RootSegment.schedule Root originalSchedule)
      (Section14RootSegment.incidence_linePathWellFormed Root
        (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic)
      (Section14RootSegment.presentations Root original) epsilon (fun _ => z))
    measurableQ (Section14RootSegment.measurable_stateRecover Root d)
  rw [recovery] at integralEq
  rw [← integralEq]
  exact M.section14_originalTree_retained_zero_outside_spatial_ball uniqueRoot connected hasAtom
    originalSchedule original positive z tau layer singleLayer nonnegativeR query spatialRadius center Q supported outside

end
end Boltzmann.Molecule.LabeledMolecule
