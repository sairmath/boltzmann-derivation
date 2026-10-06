module

public import Boltzmann.HardSphere.Section5PhysicalCreatedClusterProductCoordinates
public import Boltzmann.HardSphere.Section5CanonicalPaperSupportReduction

/-!
# Literal paper support and the original AllO history of a created source

The EXISTING total paper multiplier on the ACTUAL canonical created boundary
produces an original mixed reduction of the SAME cluster product. The proved
physical input chart pulls the original AllO AE theorem back to the complete
physical carrier. Consequently this product and the original AllO replay
agree throughout the original closed layer, on paper support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory Boltzmann.Molecule
open Section5OriginalAllOReplayNaturality
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}

/-- The literal PAPER multiplier of the actual canonical created source
implies original labeled AllO support and the SAME actual product history
throughout its closed layer. One physical-input AE set precedes all original
O indexings, and no source-flow or support equality is assumed. -/
theorem ae_definition510PhysicalCreatedPaper_originalAllO_readback
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau.1 parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative N ell s parameters s_le_N) :
    let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
    let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
    let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ indexing : Definition57ExactPaperOAtomIndexing M,
        definition57ExactTotalPaperIndicatorProduct truncated M boundary.toExactBoundary initial indexing ≠ 0 →
        ∃ reduction : AssociatedTopologicalReduction target.1.data epsilon
            (originalAllOReplay boundary.clusters.globalDeletion Identity.equivFin hd positive
              (chart initial)) tau.1,
          reduction.lineParticleEquiv = Identity.equivFin ∧
          ∀ query ≤ tau.1,
            originalAllOReplay boundary.clusters.globalDeletion Identity.equivFin hd positive
                (chart initial) query =
              definition57PhysicalClusterProductTrajectory M boundary.toExactBoundary truncated initial query := by
  let boundary := definition510PhysicalCreatedCanonicalCarrierBoundary target
  let M := definition510Equation525PhysicalCreatedTargetOneLayerMolecule target
  let chart := definition510PhysicalCreatedCanonicalInputEquiv target d
  let deleted := boundary.clusters.globalDeletion
  let wf := target.1.wellFormed
  have bounds : ∀ line : target.1.data.incidence.Line, target.1.labels line ∈ Finset.Icc 1 N := by
    intro line
    apply definition510Equation525PhysicalCreatedTarget_labels_subset target
    exact (target.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  have lowest : 1 ≤ target.1.data.layers.bounds.ellLo := by
    change 1 ≤ M.molecule.data.layers.bounds.ellLo
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have productReduction := ae_definition57CanonicalPaperSupport_associatedReduction M deleted bounds
    target.1.labels.injective truncated hd positive tau.2
  rw [← definition510PhysicalCreatedCanonicalCarrierBoundary_eq_of_labels target bounds] at productReduction
  have replay := deleted.deletion.section5_ae_initial_labeledReduction_iff_allOReplay
    hd lowest Identity.equivFin wf.definition73AtomBranchPresentationFamily tau positive
    wf.parentAcyclic.definition73AtomLinearization
  have selected := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest Identity.equivFin
    wf.definition73AtomBranchPresentationFamily wf.parentAcyclic.definition73AtomLinearization
  have preserving := measurePreserving_definition510PhysicalCreatedCanonicalInputEquiv target d
  filter_upwards [productReduction, preserving.quasiMeasurePreserving.ae replay,
    preserving.quasiMeasurePreserving.ae selected] with initial reduced replayed history
  intro indexing active
  obtain ⟨actual, particles⟩ := reduced indexing active
  have named : actual.lineParticleEquiv = Identity.equivFin := by
    apply Equiv.ext
    intro line
    let edge := (actual.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1
    have read := particles edge
    rw [actual.segmentPiece_particle_eq_lineParticle,
      actual.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf] at read
    exact read
  have initialized := definition510PhysicalCreatedClusterProduct_zero target truncated boundary initial
  have source : chart initial ∈ definition73PhysicalLabeledReductionTimeSet
      target.1.data epsilon tau Identity.equivFin {actual.absoluteClockAtomTimes} :=
    ⟨_, actual, initialized, named, Set.mem_singleton _⟩
  obtain ⟨reduction, labels, _times⟩ := (replayed {actual.absoluteClockAtomTimes}).mp source
  refine ⟨reduction, labels, ?_⟩
  obtain ⟨_, _, _, _, same⟩ := history _ actual initialized named
  have horizon : associatedTransportTime target.1.data tau.1 = tau.1 :=
    definition57ExactAssociatedTransportTime_eq M tau.1
  intro query bounded
  exact funext (same query (horizon.symm ▸ bounded))

end
end Boltzmann.HardSphere
