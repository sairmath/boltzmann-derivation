module

public import Boltzmann.Molecule.AllODeletionEndDecoration
public import Boltzmann.HardSphere.Definition322EndDecoration

/-!
# Actual mixed C/O operators under transported end retagging

The supplied all-O-deletion chain is transported step by step, retaining
its own terminal C-molecule and every physical line. Its true geometric
selected trajectory, the original mixed named support, and the actual
signed/unsigned operators and integrals are unchanged. The comparison
uses the transported chain, not an assumption that distinct choices of
terminal deletion targets have pointwise equal exceptional fallbacks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Definition322MixedEndDecoration
open Classical Boltzmann.Molecule MeasureTheory
open AllODeletionEndDecoration Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal
noncomputable section

/-- The supplied complete deletion and its actual retag transport give
identical selected mixed trajectories at EVERY initial configuration. -/
theorem trajectory_freeEndRetag {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricAllOTrajectory (freeDeleted deleted) labels hd positive tau =
      geometricAllOTrajectory deleted labels hd positive tau := by
  have naming : (freeDeleted deleted).deletion.transportNormalizedLineLabeling labels =
      deleted.deletion.transportNormalizedLineLabeling labels := by
    exact congrArg (fun lineMap : data.incidence.Line ≃ deleted.target.incidence.Line =>
      (lineMap.symm.trans labels).trans (finCongr deleted.deletion.lineCount_eq))
        (freeChain_lineEquiv deleted.deletion)
  have governing := (congrArg
    (fun normalized : NormalizedLineLabeling deleted.target.definition73FreeEndRetag.incidence =>
      definition317GeometricGoverning (d := d) (epsilon := epsilon) tau.1 normalized) naming).trans
        (Definition317EndDecoration.geometricGoverning_freeEndRetag deleted.wellFormed tau.1
          (deleted.deletion.transportNormalizedLineLabeling labels))
  funext initial time particle
  exact congrArg (fun property : ModifiedGoverningProperty d deleted.target.incidence.lineCount epsilon =>
    (alexanderModifiedDynamicsRegularRealization hd positive property).trajectory
      (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      time (finCongr deleted.deletion.lineCount_eq particle)) governing

/-- The ORIGINAL mixed named support agrees on that same selected flow;
collision and overlap occurrences retain their actual line names. -/
theorem support_freeEndRetag {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    geometricReductionSupport (freeDeleted deleted) labels hd positive tau =
      geometricReductionSupport deleted labels hd positive tau := by
  ext initial
  have same := congrFun (trajectory_freeEndRetag deleted labels hd positive tau) initial
  exact (EndpointDecorationReduction.namedAssociated_iff_freeEndRetag deleted.deletion.source_wellFormed
    (gamma := geometricAllOTrajectory (freeDeleted deleted) labels hd positive tau initial) labels).trans
    (Iff.of_eq (congrArg (fun trajectory : RawTrajectory d data.incidence.lineCount =>
      ∃ r : AssociatedTopologicalReduction data epsilon trajectory tau.1,
        r.lineParticleEquiv = labels) same))

/-- The original mixed unsigned raw-fiber operator has the same value for
EVERY density and output, including exceptional inputs. -/
theorem unsignedOperator_freeEndRetag {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricUnsignedOperator (freeDeleted deleted) labels hd positive tau density output =
      geometricUnsignedOperator deleted labels hd positive tau density output := by
  unfold geometricUnsignedOperator
  rw [trajectory_freeEndRetag deleted labels, support_freeEndRetag deleted labels]
  rfl

/-- The original mixed signed operator retains its actual O-atom parity. -/
theorem signedOperator_freeEndRetag {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricSignedOperator (freeDeleted deleted) labels hd positive tau density output =
      geometricSignedOperator deleted labels hd positive tau density output := by
  unfold geometricSignedOperator
  rw [unsignedOperator_freeEndRetag deleted labels]
  rfl

/-- Original mixed (3.11), including its own Q, per-link boundary, birth
shears, root/nonroot coordinates, volume and epsilon exponent. Real
integrals retain Bochner totalization outside their integrability domain. -/
theorem signedIntegral_freeEndRetag {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    geometricSignedIntegral (freeDeleted deleted) labels lowest hd positive tau fA boundary root =
      geometricSignedIntegral deleted labels lowest hd positive tau fA boundary root := by
  unfold geometricSignedIntegral
  rw [Definition322EndDecoration.inputQ_freeEndRetag deleted.deletion.source_wellFormed lowest labels]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with nonroot
  exact signedOperator_freeEndRetag deleted labels hd positive tau _ _

/-- Original mixed unsigned (3.12) with its actual absolute Q and boundary.
The extended nonnegative integral includes infinite values. -/
theorem unsignedIntegral_freeEndRetag {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    geometricUnsignedIntegral (freeDeleted deleted) labels lowest hd positive tau fA boundary root =
      geometricUnsignedIntegral deleted labels lowest hd positive tau fA boundary root := by
  unfold geometricUnsignedIntegral absoluteAssociatedInputQ
  rw [Definition322EndDecoration.inputQ_freeEndRetag deleted.deletion.source_wellFormed lowest labels]
  congr 1
  apply lintegral_congr
  intro nonroot
  exact congrArg ENNReal.ofReal (unsignedOperator_freeEndRetag deleted labels hd positive tau _ _)

end
end Boltzmann.HardSphere.Definition322MixedEndDecoration
