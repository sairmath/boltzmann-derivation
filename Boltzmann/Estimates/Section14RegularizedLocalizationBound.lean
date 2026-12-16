module

public import Boltzmann.Estimates.Section14RegularizedDensityIdentity
public import Boltzmann.Estimates.Section14OriginalInputBol
public import Boltzmann.Estimates.CoordinateQuotientBolControl

/-!
# Reuse the actual regularized localization pairing

The existing positivity/Tonelli/Bol-summation argument is shared by the
original mixed inputs and their Gaussian-compensated velocity tails.
Every density is the existing native Point 4 density; the complete test
and original epsilon factor stay inside it. This is only the passage
from proved input majorants to the same actual operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- A proved countable input decomposition bounds the actual regularized
Bol norm by the same coefficients and actual localized density norms. -/
theorem section14_regularized_localization_bound {d : ℕ} {I : Type*} [Countable I]
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon query outputBeta : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (A : I → ℝ≥0∞) (q : I → Definition73AllEdgeRealAssociatedVariables d (B).data.incidence → ℝ≥0∞)
    (finiteA : ∀ cells, A cells ≠ ⊤) (measurableQ : ∀ cells, Measurable (q cells))
    (dominates : ∀ state, Q state ≤ ∑' cells, A cells * q cells state) :
    bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
      schedule original epsilon query Q) ≤
      ∑' cells, A cells * bolNorm outputBeta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom
        schedule original epsilon query (q cells)) := by
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  let density := M.section14RegularizedRetainedDensity (d := d) uniqueRoot connected hasAtom schedule original epsilon query
  have pointwise (phase : PhasePoint d) : density Q phase ≤ ∑' cells, A cells * density (q cells) phase := by
    let source := retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
      (Section14RootSegment.incidence_linePathWellFormed root (B).wellFormed.linePathWellFormed (B).wellFormed.parentAcyclic)
      (Section14RootSegment.presentations root original) epsilon (fun _ => freeTransport (-query) phase)
    let prefactor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).data.incidence epsilon)
    have measurable (cells) : Measurable (fun state => A cells * q cells (Section14RootSegment.stateRecover root state)) :=
      measurable_const.mul ((measurableQ cells).comp (Section14RootSegment.measurable_stateRecover root d))
    calc
      _ ≤ prefactor * ∫⁻ state, ∑' cells, A cells * q cells (Section14RootSegment.stateRecover root state) ∂source :=
        mul_le_mul_right (lintegral_mono (fun state => dominates (Section14RootSegment.stateRecover root state))) prefactor
      _ = prefactor * ∑' cells, ∫⁻ state, A cells * q cells (Section14RootSegment.stateRecover root state) ∂source :=
        congrArg (fun value => prefactor * value) (lintegral_tsum (fun cells => (measurable cells).aemeasurable))
      _ = _ := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro cells
        rw [lintegral_const_mul' _ _ (finiteA cells)]
        exact mul_left_comm _ _ _
  calc
    _ ≤ bolNorm outputBeta (fun phase => ∑' cells, A cells * density (q cells) phase) := bolNorm_mono pointwise
    _ ≤ ∑' cells, bolNorm outputBeta (fun phase => A cells * density (q cells) phase) := section14_bolNorm_tsum_le _ _
    _ = _ := tsum_congr (fun cells => Estimates.bolNorm_const_mul outputBeta (A cells) (density (q cells)))


end
end Boltzmann.Molecule.LabeledMolecule
