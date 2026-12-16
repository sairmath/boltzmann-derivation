module

public import Boltzmann.HardSphere.Section5ActualAEMixedReduction
public import Boltzmann.HardSphere.Section5ActualAESourceNullImage
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource
public import Boltzmann.HardSphere.Section5SelectedGeometricMixedSupport

/-!
# Actual paper/source support on the original selected mixed trajectory

The actual full mixed-reduction producer and the already proved actual
closed geometric history feed the existing selected mixed-support theorem.
One shared transport proof handles both body and stronger-event consumers.
The actual physical input chart preserves volume and all original line names.
No original mixed indicator is assumed, and no underlying dynamics is rebuilt.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE

open Classical MeasureTheory Boltzmann.Molecule
open Definition322323GeometricDynamicsIntegral
open scoped NNReal

noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Shared transport of an actual mixed reduction along its closed history. -/
private theorem ae_selected_geometric_support
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N)
    (supported : Definition51FullConfiguration d N →
      Definition57ExactPaperOAtomIndexing
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) → Prop)
    (reduced :
      let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
      let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ indexing : Definition57ExactPaperOAtomIndexing M,
          supported initial indexing →
          ∃ actual : AssociatedTopologicalReduction M.molecule.data epsilon
              (physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
                parameters.Lambda parameters.Gamma initial) tau.1,
            ∀ edge : M.molecule.data.incidence.Edge,
              (actual.segmentPieceEquiv (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
                Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge))
    (history :
      let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
      let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
      let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        ∀ indexing : Definition57ExactPaperOAtomIndexing M,
          supported initial indexing → ∀ query ≤ tau.1,
            Definition317ActualGeometricDynamics.geometricTrajectory boundary.clusters.globalDeletion
              Identity.equivFin hd positive tau (chart initial) query =
              physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
                parameters.Lambda parameters.Gamma initial query) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        supported initial indexing →
        chart initial ∈ geometricReductionSupport boundary.clusters.globalDeletion
          Identity.equivFin hd positive tau := by
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let deleted := boundary.clusters.globalDeletion
  have lowest : 1 ≤ target.1.data.layers.bounds.ellLo := by
    change 1 ≤ M.molecule.data.layers.bounds.ellLo
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  have selected :=
    Section5SelectedGeometricMixedSupport.ae_actualReduction_selected_geometric_reduction_of_closed_history
      deleted Identity.equivFin hd positive tau lowest
  filter_upwards [reduced, history,
    preserving.quasiMeasurePreserving.ae selected] with initial mixed history transport
  intro indexing active
  obtain ⟨actual, particles⟩ := mixed indexing active
  have named : actual.lineParticleEquiv = Identity.equivFin := by
    apply Equiv.ext
    intro line
    let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
    have read := particles edge
    rw [actual.segmentPiece_particle_eq_lineParticle,
      actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at read
    exact read
  have initialized : physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
      parameters.Lambda parameters.Gamma initial 0 = chart initial := by
    have read := physicalCreatedCanonicalInputEquiv_clusterProduct hd positive target initial 0
    dsimp only at read
    rw [ambientComposedPartialFlowMap_zero] at read
    exact read.symm
  have horizon : associatedTransportTime target.1.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  have closed : TrajectoryPrefixEquivalent (associatedTransportTime target.1.data tau.1)
      (geometricAllOTrajectory deleted Identity.equivFin hd positive tau (chart initial))
      (physicalClusterProductTrajectory M boundary.toExactBoundary hd positive
        parameters.Lambda parameters.Gamma initial) := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    rw [horizon] at bounded
    rw [geometricAllOTrajectory_eq]
    exact history indexing active query bounded
  obtain ⟨original, originalNamed, _originalClocks⟩ := transport _ actual initialized named closed
  exact ⟨original, originalNamed⟩

/-- The original stronger paper weight consumes the shared transport. -/
theorem ae_physicalCreatedPaperWeight_geometric_support
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
          tau.1 initial indexing ≠ 0 →
        chart initial ∈ geometricReductionSupport boundary.clusters.globalDeletion
          Identity.equivFin hd positive tau := by
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let deleted := boundary.clusters.globalDeletion
  have bounds : ∀ line : target.1.data.incidence.Line, target.1.labels line ∈ Finset.Icc 1 N := by
    intro line
    apply definition510Equation525PhysicalCreatedTarget_labels_subset target
    exact (target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  have reduced := ae_canonicalPaperSupport_associatedReduction M deleted bounds
    target.1.labels.injective hd positive parameters.Lambda parameters.Gamma tau.1 tau.2
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target bounds] at reduced
  exact ae_selected_geometric_support hd positive tau target
    (fun initial indexing => paperWeight M boundary.toExactBoundary hd positive
      parameters.Lambda parameters.Gamma tau.1 initial indexing ≠ 0)
    reduced (ae_physicalCreatedPaperWeight_geometric_history hd positive tau target)

/-- Nonzero complete actual source weight supplies the same ORIGINAL
selected mixed support. The forest sign, full paper weight and AL product
remain in the source predicate; none is substituted for that support. -/
theorem ae_physicalSourceWeight_geometric_support
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive two tau.1 source initial ≠ 0 →
        chart initial ∈ geometricReductionSupport boundary.clusters.globalDeletion
          Identity.equivFin hd positive tau := by
  filter_upwards [ae_physicalCreatedPaperWeight_geometric_support hd positive tau
    (definition510Equation525PhysicalForget source)] with initial supported
  intro active
  exact supported _ ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2)

namespace Topological

/-- The literal body paper weight supplies the original selected mixed support. -/
theorem ae_physicalCreatedPaperWeight_geometric_support
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        paperWeight M boundary.toExactBoundary hd positive parameters.Lambda parameters.Gamma
          tau.1 initial indexing ≠ 0 →
        chart initial ∈ geometricReductionSupport boundary.clusters.globalDeletion
          Identity.equivFin hd positive tau := by
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let deleted := boundary.clusters.globalDeletion
  have bounds : ∀ line : target.1.data.incidence.Line, target.1.labels line ∈ Finset.Icc 1 N := by
    intro line
    apply definition510Equation525PhysicalCreatedTarget_labels_subset target
    exact (target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  have reduced := ae_canonicalPaperSupport_associatedReduction M deleted bounds
    target.1.labels.injective hd positive parameters.Lambda parameters.Gamma tau.1 tau.2
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target bounds] at reduced
  exact ae_selected_geometric_support hd positive tau target
    (fun initial indexing => paperWeight M boundary.toExactBoundary hd positive
      parameters.Lambda parameters.Gamma tau.1 initial indexing ≠ 0)
    reduced (ae_physicalCreatedPaperWeight_geometric_history hd positive tau target)

/-- Nonzero complete actual source weight supplies the same ORIGINAL
selected mixed support. The forest sign, full paper weight and AL product
remain in the source predicate; none is substituted for that support. -/
theorem ae_physicalSourceWeight_geometric_support
    (two : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative N ell s parameters s_le_N) :
    let target := definition510Equation525PhysicalForget source
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      physicalSourceWeight hd positive two tau.1 source initial ≠ 0 →
        chart initial ∈ geometricReductionSupport boundary.clusters.globalDeletion
          Identity.equivFin hd positive tau := by
  filter_upwards [ae_physicalCreatedPaperWeight_geometric_support hd positive tau
    (definition510Equation525PhysicalForget source)] with initial supported
  intro active
  exact supported _ ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2)

end Topological

end

end Boltzmann.HardSphere.Section5ActualAE
