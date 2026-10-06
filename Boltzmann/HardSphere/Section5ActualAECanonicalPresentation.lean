module

public import Boltzmann.HardSphere.Section5ActualAEMoleculePresentation
public import Boltzmann.HardSphere.Section5TopologicalMoleculePresentation
public import Boltzmann.HardSphere.Section5TopologicalPaperWeight
public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalBoundedOrientedDocking
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation525Definition33Bridge
public import Boltzmann.Molecule.ODeletionGlobalConfluence

/-!
# Existing canonical docking on actual physical created targets

The original created targets provide their full physical label carriers
and actual complete deletions. Published O-deletion confluence and endpoint
canonical docking compare these independently chosen deletions. All-label
physical isomorphism makes the induced ambient action the identity.
The actual molecule-event theorem then identifies the literal cluster factor.
The body cluster factor uses the same docking and actual body witness map.
No new deletion, restriction or normal-form comparison is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {first second : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N}

private theorem created_bounds
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (line : target.1.data.incidence.Line) : target.1.labels line ∈ Finset.Icc 1 N :=
  definition510Equation525PhysicalCreatedTarget_labels_subset target
    ((target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩)

/-- Full original physical labels force the canonical induced ambient
permutation to be the identity, including isolated particle lines. -/
theorem physicalCreatedInducedPermutation_eq_refl
    (iso : PhysicalLabeledMoleculeIso first.1 second.1) :
    definition57ExactEquation510InducedAmbientPermutation
        (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso)
        (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary.ambient
        (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary.ambient =
      Equiv.refl (Definition46ParticleLabel N) := by
  let sourceAmbient := definition510Equation525PhysicalCreatedTargetExactAmbientRealization first
  let targetAmbient := definition510Equation525PhysicalCreatedTargetExactAmbientRealization second
  apply Equiv.ext
  intro label
  have member : label ∈ sourceAmbient.particleSet := by
    rw [definition510Equation525PhysicalCreatedTargetExactAmbientRealization_particleSet]
    exact Finset.mem_univ _
  obtain ⟨line, naming⟩ := sourceAmbient.lineLabelEquiv.surjective ⟨label, member⟩
  have sourceName : (sourceAmbient.lineLabelEquiv line).1 = label := congrArg Subtype.val naming
  change definition57ExactEquation510InducedAmbientPermutation
    (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso) sourceAmbient targetAmbient label = label
  rw [← sourceName, definition57ExactEquation510InducedAmbientPermutation_lineLabel]
  apply Subtype.ext
  exact (targetAmbient.label_eq _).trans
    ((iso.label_map line).trans (sourceAmbient.label_eq line).symm)

/-- The already constructed full canonical cluster comparison, specialized
to the actual original created boundaries and their independently chosen
deletions. No docking or normal-form hypothesis is required. -/
def physicalCreatedClusterDocking
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (cluster : Definition57ExactCluster first.1) :
    Definition57ExactEquation510ClusterMoleculeDockingAt
      (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
      (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
      (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso) cluster := by
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved
    (definition510PhysicalCreatedCanonicalCarrierBoundary first).clusters.globalDeletion
    (definition510PhysicalCreatedCanonicalCarrierBoundary second).clusters.globalDeletion
    (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso)
  have docking := witness.clusterMoleculeDockingAt (created_bounds first) (created_bounds second)
    first.1.labels.injective second.1.labels.injective cluster
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels first (created_bounds first),
    ← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels second (created_bounds second)] at docking
  exact docking

/-- The original joined-pair comparison retains BOTH possible orientations
and the precise represented edges on the actual created boundaries. -/
def physicalCreatedOrientedJoinedPairDocking
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (pair : Definition57ExactJoinedClusterEdgePair
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)) :
    Definition57ExactEquation510OrientedJoinedPairDockingAt
      (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
      (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
      (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso) pair := by
  let witness := definition57ExactCanonicalDockingWitnessAt_ofAllODeletionIsoNormalFormCriterion
    allODeletionIsoNormalFormCriterion_proved
    (definition510PhysicalCreatedCanonicalCarrierBoundary first).clusters.globalDeletion
    (definition510PhysicalCreatedCanonicalCarrierBoundary second).clusters.globalDeletion
    (Boltzmann.HardSphere.PhysicalLabeledMoleculeIso.toDefinition57OrderPreservingNonrootRelabeling iso)
  have docking := definition57ExactCanonicalOrientedJoinedPairDockingAt
    (created_bounds first) (created_bounds second) first.1.labels.injective second.1.labels.injective witness pair
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels first (created_bounds first),
    ← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels second (created_bounds second)] at docking
  exact docking

/-- The complete original actual cluster factor is pointwise independent
of physical presentation, with the entire original deleted-cluster carrier. -/
theorem physicalCreatedClusterSupportIndicator_presentation_eq
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
        (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
        hd positive Lambda Gamma tau initial =
      clusterSupportIndicator (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)
        (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
        hd positive Lambda Gamma tau initial := by
  unfold clusterSupportIndicator
  apply Fintype.prod_equiv iso.dataIso.incidenceIso.deletedClusterEquiv
  intro cluster
  let docking := physicalCreatedClusterDocking iso cluster
  have labels := docking.label_eq
  rw [physicalCreatedInducedPermutation_eq_refl iso] at labels
  have events := actualMoleculeEvent_iso_iff hd positive Lambda Gamma tau docking.iso labels initial
  rw [propext events]
  rfl

namespace Topological

/-- The complete original actual cluster factor is pointwise independent
of physical presentation, with the entire original deleted-cluster carrier. -/
theorem physicalCreatedClusterSupportIndicator_presentation_eq
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0)
    (iso : PhysicalLabeledMoleculeIso first.1 second.1)
    (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator (definition510Equation525PhysicalCreatedTargetOneLayerMolecule first)
        (definition510PhysicalCreatedCanonicalCarrierBoundary first).toExactBoundary
        hd positive Lambda Gamma tau initial =
      clusterSupportIndicator (definition510Equation525PhysicalCreatedTargetOneLayerMolecule second)
        (definition510PhysicalCreatedCanonicalCarrierBoundary second).toExactBoundary
        hd positive Lambda Gamma tau initial := by
  unfold clusterSupportIndicator
  apply Fintype.prod_equiv iso.dataIso.incidenceIso.deletedClusterEquiv
  intro cluster
  let docking := physicalCreatedClusterDocking iso cluster
  have labels := docking.label_eq
  rw [physicalCreatedInducedPermutation_eq_refl iso] at labels
  have events := actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau docking.iso labels initial
  rw [propext events]
  rfl

end Topological

end
end Boltzmann.HardSphere.Section5ActualAE
