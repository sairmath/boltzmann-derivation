module

public import Boltzmann.Estimates.Section14RegularizedLocalizedBol
public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource

/-!
# The actual regularized density equals the original retained expression

Section 14.3 Point 5 compares error and source before regularization, while
its operation trees act after Point 4. The existing native recovery law
identifies these two actual density expressions at every supplied phase,
with the full original observable and integer epsilon normalization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory RetainedFixedTopDisintegration Kinetic
open scoped ENNReal
noncomputable section

/-- The existing every-root recovery identity, applied to the actual
normalized density consumed by the Section 14 subcase estimates. -/
theorem section14RegularizedRetainedDensity_eq_original (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) {d : ℕ}
    (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
    (original : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) (phase : PhasePoint d) :
    M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query Q phase =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence epsilon) *
        ∫⁻ state, Q state ∂retainedFixedTopKernel schedule
          (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed.linePathWellFormed original
          epsilon (fun _ => freeTransport (-query) phase) := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  have recovered := Section14RootSegment.retainedFixedTopKernel_map_recover root schedule
    B.wellFormed.linePathWellFormed B.wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) original positive
    (fun _ => freeTransport (-query) phase)
  have integral := congrArg (fun mu => ∫⁻ state, Q state ∂mu) recovered
  rw [lintegral_map measurableQ (Section14RootSegment.measurable_stateRecover root d)] at integral
  exact congrArg (fun value => ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d B.data.incidence epsilon) * value) integral

end
end Boltzmann.Molecule.LabeledMolecule
