module

public import Boltzmann.HardSphere.Section5RetainedCanonicalCaps

/-!
# The actual retained molecule's own closed geometric history

Its unchanged physical labels construct the genuine projection chart. The
existing coordinate projection theorem supplies conull pullback, including
empty retained regions. Static original component caps were proved above.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

/-- Actual physical inclusion of every molecule particle, without renaming labels. -/
def canonicalPhysicalInputEmbedding : Fin M.molecule.data.incidence.lineCount ↪ Fin N where
  toFun particle := definition46ParticleLabelEquivFin N
    ⟨M.molecule.labels (Identity.equivFin.symm particle), bounds (Identity.equivFin.symm particle)⟩
  inj' := by
    intro first second same
    apply Identity.equivFin.symm.injective
    apply M.molecule.labels.injective
    exact congrArg Subtype.val ((definition46ParticleLabelEquivFin N).injective same)

/-- Original full configurations restricted to the literal molecule lines. -/
def canonicalPhysicalInput {d : ℕ} (initial : Definition51FullConfiguration d N) :
    Configuration d M.molecule.data.incidence.lineCount := fun particle =>
  initial ⟨M.molecule.labels (Identity.equivFin.symm particle), bounds (Identity.equivFin.symm particle)⟩

/-- The actual projection pulls back ordinary-volume null sets. -/
theorem canonicalPhysicalInput_quasiMeasurePreserving (d : ℕ) :
    MeasureTheory.QuasiMeasurePreserving (canonicalPhysicalInput M bounds (d := d)) volume volume := by
  have result := (configuration_restrict_quasiMeasurePreserving
    (d := d) (canonicalPhysicalInputEmbedding M bounds)).comp
    (measurePreserving_definition51FullConfigurationEquiv d N).quasiMeasurePreserving
  convert result using 1 <;> try rfl
  funext initial particle
  exact (congrArg initial ((definition46ParticleLabelEquivFin N).symm_apply_apply _)).symm

/-- The input reads the exact original one-based label of each particle line. -/
theorem canonicalPhysicalInput_line {d : ℕ} (initial : Definition51FullConfiguration d N)
    (line : M.molecule.data.incidence.Line) :
    canonicalPhysicalInput M bounds initial (Identity.equivFin line) =
      initial ⟨M.molecule.labels line, bounds line⟩ := by
  unfold canonicalPhysicalInput
  simp only [Equiv.symm_apply_apply]

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The retained molecule's independently constructed all-O geometric flow
is its actual cluster product, using retained BODY events alone. -/
theorem ae_retainedCanonical_geometric_history :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 →
      ∀ query ≤ tau.1,
        geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin hd positive tau
            (canonicalPhysicalInput (retainedCanonicalOneLayer split) (retainedCanonical_labelBounds split) initial) query =
          physicalClusterProductTrajectory (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
            hd positive parameters.Lambda parameters.Gamma initial query :=
  ae_canonicalClusterSupport_geometric_history (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive
    parameters.Lambda parameters.Gamma tau
    (canonicalPhysicalInput (retainedCanonicalOneLayer split) (retainedCanonical_labelBounds split))
    (canonicalPhysicalInput_line (retainedCanonicalOneLayer split) (retainedCanonical_labelBounds split))
    (canonicalPhysicalInput_quasiMeasurePreserving (retainedCanonicalOneLayer split) (retainedCanonical_labelBounds split) d)
    (retainedCanonical_deleted_componentCaps split)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
