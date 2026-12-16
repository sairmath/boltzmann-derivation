module

public import Boltzmann.Molecule.Section14RegularizedSpatialSupport
public import Boltzmann.Estimates.Section14SpatialBallBolBound

/-!
# Point 2: the actual regularized Bol-zero norm reduces to its supremum

The original full-Q support and velocity cutoff give the actual root ball
through the native recovery identity. The existing lattice-ball count then
bounds Bol-zero by a polynomial spatial factor times the ordinary supremum
over all root phases. No pointwise output bound is assumed. This is the
localization reduction; the later subcase estimate is still required.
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
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)

local notation "Boundary" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom

/-- The actual normalized regularized integral, with the original test
and the paper's inverse free transport at the supplied root phase. -/
def section14RegularizedRetainedDensity {d : ℕ}
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon query : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d (Boundary).data.incidence → ℝ≥0∞)
    (phase : PhasePoint d) : ℝ≥0∞ :=
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Boundary).data.incidence epsilon) *
    ∫⁻ state, Q (Section14RootSegment.stateRecover Root state)
      ∂retainedFixedTopKernel (Section14RootSegment.schedule Root originalSchedule)
        (Section14RootSegment.incidence_linePathWellFormed Root
          (Boundary).wellFormed.linePathWellFormed (Boundary).wellFormed.parentAcyclic)
        (Section14RootSegment.presentations Root original) epsilon (fun _ => freeTransport (-query) phase)

/-- The actual localized operator's Bol-zero norm is bounded by its
ordinary all-phase supremum with the proved polynomial lattice count.
The original domain, cutoffs and localized bottom input supply the support. -/
theorem section14_regularized_localized_bol_zero_le {d : ℕ}
    (originalSchedule : (Boundary).data.incidence.Definition73AtomLinearization)
    (original : (Boundary).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (layer : ℕ)
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).1 = layer)
    {R : ℝ} (nonnegativeR : 0 ≤ R) (query : ℝ) {spatialRadius : ℝ}
    (nonnegativeSpatial : 0 ≤ spatialRadius) (center : Fin d → ℤ)
    (Q : Definition73AllEdgeRealAssociatedVariables d (Boundary).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q)
    (supported : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain (Boundary).data.layers tau ∧
      (∀ edge, ‖(state.1 edge).2‖ ≤ R) ∧
      ‖(state.1 ((Boundary).wellFormed.lineEndWellFormed.bottomEndOf
        (M.section14RootLine uniqueRoot)).1).1 - latticePosition center‖ ≤ spatialRadius) :
    let density := M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
      originalSchedule original epsilon query Q
    let radius := (2 * (((layer : ℝ) + 1) * (tau.1 : ℝ)) * M.data.incidence.atomCount + |query|) * R + spatialRadius
    bolNorm 0 density ≤
      (((2 * (Int.ceil (radius + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) *
        ⨆ phase : PhasePoint d, density phase := by
  dsimp only
  let density := M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
    originalSchedule original epsilon query Q
  apply Estimates.section14_bolNorm_zero_supported_ball_le density center (by positivity)
  · intro phase
    exact le_iSup (fun phase : PhasePoint d => density phase) phase
  · intro phase outside
    have transported : freeTransport query (freeTransport (-query) phase) = phase :=
      (freeTransportEquiv query).apply_symm_apply phase
    have zero := M.section14_regularized_zero_outside_spatial_ball uniqueRoot connected hasAtom
      originalSchedule original positive (freeTransport (-query) phase) tau layer singleLayer
      nonnegativeR query spatialRadius (latticePosition center) Q measurableQ supported
      (by rw [transported]; exact outside)
    exact (congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Boundary).data.incidence epsilon) * value)
        zero).trans (mul_zero _)

end
end Boltzmann.Molecule.LabeledMolecule
