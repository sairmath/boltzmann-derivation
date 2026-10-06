module

public import Boltzmann.Molecule.Definition317EndDecoration
public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral

/-!
# Actual C-molecule transport and end decorations

Definitions 3.17 and 3.22--3.23, arXiv:2408.07818v3, pp.30 and 33.
For a C-molecule, the genuine geometric governing property, the selected
trajectory, the named reduction support and the original raw-fiber operator
are unchanged by freeing its end decorations. This is an identity of actual
operators, including their exceptional fallback; it does not erase classes
or justify dropping any source term in (5.87). It does not assert that a
particular input has nonzero weight.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition322EndDecoration
open Classical Boltzmann.Molecule MeasureTheory
open Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal
noncomputable section

private theorem selfTrajectory {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricAllOTrajectory (allODeletedCMoleculeSelf data wf isC) labels hd positive tau =
      (alexanderModifiedDynamicsRegularRealization hd positive
        (definition317GeometricGoverning tau.1 labels)).trajectory := by
  have naming : (allODeletedCMoleculeSelf data wf isC).deletion.transportNormalizedLineLabeling labels =
      labels := by
    apply Equiv.ext
    intro line
    exact (AllODeletion.transportNormalizedLineLabeling_apply
      (allODeletedCMoleculeSelf data wf isC).deletion labels line)
  have chart (initial : Configuration d data.incidence.lineCount) :
      (allODeletedCMoleculeSelf data wf isC).deletion.definition73PhysicalConfigurationMeasurableEquiv d initial =
        initial := by
    funext particle
    exact AllODeletion.definition73PhysicalConfigurationMeasurableEquiv_apply
      (allODeletedCMoleculeSelf data wf isC).deletion initial particle
  funext initial time particle
  unfold geometricAllOTrajectory
  rw [naming, chart]
  rfl

/-- Same selected trajectory at EVERY input after freeing C-molecule ends.
The equality comes from the full geometric predicate, not an AE replay law. -/
theorem trajectory_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricAllOTrajectory (allODeletedCMoleculeSelf data.definition73FreeEndRetag
        wf.definition73FreeEndRetag isC) labels hd positive tau =
      geometricAllOTrajectory (allODeletedCMoleculeSelf data wf isC) labels hd positive tau := by
  rw [selfTrajectory, selfTrajectory, Definition317EndDecoration.geometricGoverning_freeEndRetag wf]
  rfl

/-- The actual named support of the SAME selected trajectory is identical.
No integrability, fullness or zero-weight assumption is used. -/
theorem support_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricReductionSupport (allODeletedCMoleculeSelf data.definition73FreeEndRetag
        wf.definition73FreeEndRetag isC) labels hd positive tau =
      geometricReductionSupport (allODeletedCMoleculeSelf data wf isC) labels hd positive tau := by
  ext initial
  have same := congrFun (trajectory_freeEndRetag wf isC labels hd positive tau) initial
  exact (EndpointDecorationReduction.namedAssociated_iff_freeEndRetag wf
    (gamma := geometricAllOTrajectory (allODeletedCMoleculeSelf data.definition73FreeEndRetag
      wf.definition73FreeEndRetag isC) labels hd positive tau initial) labels).trans
    (Iff.of_eq (congrArg (fun trajectory : RawTrajectory d data.incidence.lineCount =>
      ∃ r : AssociatedTopologicalReduction data epsilon trajectory tau.1,
        r.lineParticleEquiv = labels) same))

/-- The original unsigned raw-fiber transport has exactly the same value
for EVERY real density and output under free retagging of a C-molecule. -/
theorem unsignedOperator_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricUnsignedOperator (allODeletedCMoleculeSelf data.definition73FreeEndRetag
        wf.definition73FreeEndRetag isC) labels hd positive tau density output =
      geometricUnsignedOperator (allODeletedCMoleculeSelf data wf isC)
        labels hd positive tau density output := by
  unfold geometricUnsignedOperator
  rw [trajectory_freeEndRetag wf isC labels, support_freeEndRetag wf isC labels]
  rfl

/-- The signed operator also retains its literal O-atom parity. -/
theorem signedOperator_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricSignedOperator (allODeletedCMoleculeSelf data.definition73FreeEndRetag
        wf.definition73FreeEndRetag isC) labels hd positive tau density output =
      geometricSignedOperator (allODeletedCMoleculeSelf data wf isC)
        labels hd positive tau density output := by
  unfold geometricSignedOperator
  rw [unsignedOperator_freeEndRetag wf isC labels]
  rfl

private theorem linkFactor_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) {d : ℕ} (epsilon : ℝ)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (initial : Configuration d data.incidence.lineCount) :
    initialLinkFactor wf.definition73FreeEndRetag labels boundary epsilon initial =
      initialLinkFactor wf labels boundary epsilon initial := by
  apply Finset.prod_congr rfl
  intro link _
  unfold initialLinkSingleFactor initialLinkDistance
  congr 1
  exact congrArg (particleLinePairDistance labels.toLineLabeling initial)
    (data.links.definition73FreeEndRetag_linkLines wf.lineEndWellFormed
      wf.definition73FreeEndRetag.lineEndWellFormed link)

/-- The exact (3.13) input, with each original link's SAME boundary
convention, is unchanged. Birth times, shears and all line identities stay
literal; this is not an arbitrary class-weight invariance assumption. -/
theorem inputQ_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) {d : ℕ} (epsilon : ℝ)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention) :
    associatedInputQ (data := data.definition73FreeEndRetag) lowest labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary wf.definition73FreeEndRetag labels epsilon boundary) =
      associatedInputQ lowest labels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary wf labels epsilon boundary) := by
  funext initial
  exact congrArg (fun value => value * ∏ line : data.incidence.Line,
    fA (associatedInputStartTime lowest tau line) (associatedInputShiftedPhase labels tau initial line))
      (linkFactor_freeEndRetag wf labels epsilon boundary initial)

/-- Literal signed (3.11), including its epsilon exponent and original
root/nonroot coordinate split, is equal under C-molecule free retagging.
As in its definition, the Bochner integral is totalized when nonintegrable. -/
theorem signedIntegral_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    geometricSignedIntegral (allODeletedCMoleculeSelf data.definition73FreeEndRetag
        wf.definition73FreeEndRetag isC) labels lowest hd positive tau fA boundary root =
      geometricSignedIntegral (allODeletedCMoleculeSelf data wf isC)
        labels lowest hd positive tau fA boundary root := by
  unfold geometricSignedIntegral
  rw [inputQ_freeEndRetag wf lowest labels]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with nonroot
  exact signedOperator_freeEndRetag wf isC labels hd positive tau _ _

/-- Literal unsigned (3.12) is equal as an extended nonnegative integral;
infinite values are retained, with no integrability premise. -/
theorem unsignedIntegral_freeEndRetag {data : MoleculeData} (wf : data.WellFormed)
    (isC : data.IsCMolecule) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    geometricUnsignedIntegral (allODeletedCMoleculeSelf data.definition73FreeEndRetag
        wf.definition73FreeEndRetag isC) labels lowest hd positive tau fA boundary root =
      geometricUnsignedIntegral (allODeletedCMoleculeSelf data wf isC)
        labels lowest hd positive tau fA boundary root := by
  unfold geometricUnsignedIntegral absoluteAssociatedInputQ
  rw [inputQ_freeEndRetag wf lowest labels]
  congr 1
  apply lintegral_congr
  intro nonroot
  exact congrArg ENNReal.ofReal (unsignedOperator_freeEndRetag wf isC labels hd positive tau _ _)

end
end Boltzmann.HardSphere.Definition322EndDecoration
