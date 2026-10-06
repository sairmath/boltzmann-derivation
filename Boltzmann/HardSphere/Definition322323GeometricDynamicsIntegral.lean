module

public import Boltzmann.HardSphere.Definition317ActualGeometricDynamics
public import Boltzmann.Molecule.AssociatedReductionFinitePredecessors
public import Boltzmann.Molecule.AssociatedIntegral

/-!
# Definitions 3.22--3.23 for the geometric prescribed dynamics

Locked source: arXiv:2408.07818v3, Definition 3.17 and equations
(3.8)--(3.13), pages 30 and 33. The actual selected trajectory below uses
the geometric history-dependent property WITH its given layer width.
For a mixed molecule it uses the genuine AllO deletion and transports
every original particle coordinate, including empty lines, by the existing
literal physical chart. It does not identify this property with the older
time-blind atom-word replay.

The indicator is the original named mixed reduction of this SAME selected
trajectory. At each output its supported raw fiber is finite by actual
physical predecessors, so every real input has an absolutely summable
indicator-weighted series, including contributions from exceptional inputs.
No total certified dynamics, measurable selection, raw-fiber finiteness or
caller-supplied summability is assumed. The raw representative's exceptional
fallback is not claimed to obey the governing rule.

The signed and unsigned marginals retain the original Q, initial-link
boundary convention, birth times, shear, epsilon power and exact nonroot
carrier. The unsigned integral is ENNReal and may be infinite. The signed
Bochner definition is totalized outside its integrability domain; no claim
of integrability at every root is made. The physical collision/gate law on
one initial conull set is supplied separately by the geometric dynamics
construction, whose trajectory is identified pointwise below, not by a
comparison with another replay.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

/-- The selected dynamics of the genuine geometric property of Definition
3.17, with its layer width, read back in ALL original mixed coordinates. -/
def geometricAllOTrajectory {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d data.incidence.lineCount) : RawTrajectory d data.incidence.lineCount :=
  fun time particle => (alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning tau.1 (deleted.deletion.transportNormalizedLineLabeling labels))).trajectory
    (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
    time (finCongr deleted.deletion.lineCount_eq particle)

/-- This is exactly the original-coordinate geometric trajectory whose
actual certificate, collision iff and uniqueness have already been proved
on one initial conull set before all widths and queries. The readback
identity itself holds also on exceptional inputs, at every time and line. -/
theorem geometricAllOTrajectory_eq {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d data.incidence.lineCount) :
    geometricAllOTrajectory deleted labels hd positive tau initial =
      Definition317ActualGeometricDynamics.geometricTrajectory deleted labels hd positive tau initial := by
  funext time particle
  exact (Definition317ActualGeometricDynamics.geometricTrajectory_deleted_readback
    deleted labels hd positive tau initial time particle).symm

/-- The literal original initial configuration is preserved, also on the
regular realization's exceptional fallback and on empty line carriers. -/
theorem geometricAllOTrajectory_zero {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (initial : Configuration d data.incidence.lineCount) :
    geometricAllOTrajectory deleted labels hd positive tau initial 0 = initial := by
  funext particle
  unfold geometricAllOTrajectory
  rw [ModifiedDynamicsRegularRealization.trajectory_zero]
  exact deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv_apply initial particle

/-- Equation (3.8) on the SAME geometric selected trajectory, using the
original mixed molecule, original duration and original particle labels. -/
def geometricReductionSupport {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Set (Configuration d data.incidence.lineCount) :=
  {initial | ∃ actual : AssociatedTopologicalReduction data epsilon
    (geometricAllOTrajectory deleted labels hd positive tau initial) tau.1,
    actual.lineParticleEquiv = labels}

/-- Every supported physical endpoint fiber is finite. The proof retains
all initial configurations, not just a selected conull initial domain. -/
theorem finite_geometricSupportedFiber {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (output : Configuration d data.incidence.lineCount) :
    Set.Finite {initial | geometricAllOTrajectory deleted labels hd positive tau initial
        (associatedTransportTime data tau.1) = output ∧
      initial ∈ geometricReductionSupport deleted labels hd positive tau} := by
  apply (finite_associatedReduction_physicalQuery_predecessors (epsilon := epsilon) tau.1
    (associatedTransportTime data tau.1) ⟨zero_le, le_rfl⟩ output).subset
  rintro initial ⟨endpoint, actual, _named⟩
  exact ⟨geometricAllOTrajectory deleted labels hd positive tau initial, actual,
    geometricAllOTrajectory_zero deleted labels hd positive tau initial, endpoint⟩

/-- Every real density has a summable indicator-weighted raw fiber series,
without a convergence or integrability premise. -/
theorem summable_geometricSupportedFiber {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    Summable (fun initial : {initial // geometricAllOTrajectory deleted labels hd positive tau initial
        (associatedTransportTime data tau.1) = output} =>
      (geometricReductionSupport deleted labels hd positive tau).indicator density initial.1) := by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.of_injOn (f := fun initial => initial.1) ?_
    Subtype.val_injective.injOn (finite_geometricSupportedFiber deleted labels hd positive tau output)
  intro initial nonzero
  refine ⟨initial.property, ?_⟩
  by_contra absent
  exact nonzero (indicator_of_notMem absent density)

/-- The same literal series is absolutely summable at EVERY output for
EVERY real density. No absolute convergence is inferred from an AE identity. -/
theorem summable_abs_geometricSupportedFiber {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    Summable (fun initial : {initial // geometricAllOTrajectory deleted labels hd positive tau initial
        (associatedTransportTime data tau.1) = output} =>
      |(geometricReductionSupport deleted labels hd positive tau).indicator density initial.1|) := by
  have summable := summable_geometricSupportedFiber deleted labels hd positive tau
    (fun initial => |density initial|) output
  convert summable using 1
  funext initial
  by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau <;>
    simp only [indicator_apply, member, ite_true, ite_false, abs_zero]

/-- The unsigned operator in (3.10) is the raw preimage sum AFTER the
original mixed indicator. These bars do not take the absolute value of f. -/
def geometricUnsignedOperator {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) : ℝ :=
  ∑' initial : {initial // geometricAllOTrajectory deleted labels hd positive tau initial
      (associatedTransportTime data tau.1) = output},
    (geometricReductionSupport deleted labels hd positive tau).indicator density initial.1

/-- The original equation-(3.10) sign, applied to the SAME unsigned sum. -/
def geometricSignedOperator {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) : ℝ :=
  overlapAtomSign data * geometricUnsignedOperator deleted labels hd positive tau density output

/-- Literal (3.10), retaining the original raw preimages, elapsed layer
duration, mixed reduction support and O-atom parity. -/
theorem geometricSignedOperator_eq_sign_mul_tsum {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricSignedOperator deleted labels hd positive tau density output =
      (-1 : ℝ) ^ data.incidence.overlapAtomNumber *
        ∑' initial : {initial // geometricAllOTrajectory deleted labels hd positive tau initial
            (associatedTransportTime data tau.1) = output},
          (geometricReductionSupport deleted labels hd positive tau).indicator density initial.1 := rfl

/-- A nonnegative input has a nonnegative actual unsigned transport value,
so the ENNReal marginal below does not truncate a negative absolute-Q value. -/
theorem geometricUnsignedOperator_nonneg {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (nonnegative : ∀ initial, 0 ≤ density initial)
    (output : Configuration d data.incidence.lineCount) :
    0 ≤ geometricUnsignedOperator deleted labels hd positive tau density output := by
  apply tsum_nonneg
  intro initial
  by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau
  · rw [indicator_of_mem member]
    exact nonnegative initial.1
  · rw [indicator_of_notMem member]

/-- Equation (3.11) with the original complete Q from (3.13). This real
Bochner definition is totalized outside the actual root integrability domain. -/
def geometricSignedIntegral {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) : ℝ :=
  associatedIntegralEpsilonFactor d data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d data,
      geometricSignedOperator deleted labels hd positive tau
        (associatedInputQ lowest labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary))
        (assembleMoleculeConfiguration labels (root, nonroot))

/-- Equation (3.12) with absolute Q and the original unsigned operator.
The extended nonnegative integral retains infinity without totalization. -/
def geometricUnsignedIntegral {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
    ∫⁻ nonroot : MoleculeNonrootConfiguration d data, ENNReal.ofReal
      (geometricUnsignedOperator deleted labels hd positive tau
        (absoluteAssociatedInputQ lowest labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary))
        (assembleMoleculeConfiguration labels (root, nonroot)))

/-- Literal signed marginal formula on the true geometric trajectory;
Q is signed, and all nonroot coordinates are the original ones. -/
theorem geometricSignedIntegral_eq {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    geometricSignedIntegral deleted labels lowest hd positive tau fA boundary root =
      associatedIntegralEpsilonFactor d data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d data,
          (-1 : ℝ) ^ data.incidence.overlapAtomNumber *
            geometricUnsignedOperator deleted labels hd positive tau
              (associatedInputQ lowest labels tau fA
                (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary))
              (assembleMoleculeConfiguration labels (root, nonroot)) := rfl

/-- Literal nonnegative marginal formula with absolute value on the FULL
original Q, not on the signed transport output. Infinity remains possible. -/
theorem geometricUnsignedIntegral_eq {data : MoleculeData}
    (deleted : AllODeletedCMolecule data) (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    geometricUnsignedIntegral deleted labels lowest hd positive tau fA boundary root =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
        ∫⁻ nonroot : MoleculeNonrootConfiguration d data, ENNReal.ofReal
          (geometricUnsignedOperator deleted labels hd positive tau
            (fun initial => |associatedInputQ lowest labels tau fA
              (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed labels epsilon boundary) initial|)
            (assembleMoleculeConfiguration labels (root, nonroot))) := rfl

end
end Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
