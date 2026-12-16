module

public import Boltzmann.HardSphere.Section5ActualAECanonicalBounded
public import Boltzmann.HardSphere.SingleLayerRerooting
public import Boltzmann.HardSphere.RootedPenroseMolecule
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation52

/-!
# Actual Definition-5.3 body events under the existing physical rerooting

Use the existing reroot operation, which changes only finish-layer markers.
The actual subset trajectory, every physical label, incidence, event clock,
layer window and particle-line reader are unchanged. The BODY reduction
certificate therefore transports in both directions pointwise. Existing
canonical bounded existence then supplies every fixed external root set on
the same original input conull set, without summing over root markings.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original full-label C-molecule with only its external root markers
changed by the EXISTING reroot construction. All physical names remain. -/
def rerootFullC {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (roots : Finset ℕ) : Definition55FullOneLayerCMolecule N ell :=
  ⟨{ data := definition57RerootMoleculeData (definition510BaseLabeledMolecule base) roots
     wellFormed := definition57RerootMoleculeData_wellFormed (definition510BaseLabeledMolecule base) roots
     isCMolecule := base.1.isCMolecule
     layer_positive := base.1.layer_positive
     lowestLayer_eq := base.1.lowestLayer_eq
     highestLayer_eq := base.1.highestLayer_eq
     particleSet := base.1.particleSet
     lineLabelEquiv := base.1.lineLabelEquiv }, base.2⟩

/-- The rerooted original carrier has exactly the specified external root
set, provided those labels belong to the unchanged physical particles. -/
theorem rerootFullC_rootLabelSet {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (roots : Finset ℕ) (included : roots ⊆ Finset.Icc 1 N) :
    (definition510BaseLabeledMolecule (rerootFullC base roots)).labels.rootLabelSet
      (rerootFullC base roots).1.data.layers = roots := by
  apply definition57RerootLabeledMolecule_rootLabelSet_eq (definition510BaseLabeledMolecule base)
  change roots ⊆ (definition510BaseLineLabeling base).labelSet
  rw [definition510BaseLineLabeling_labelSet]
  exact included

private def rerootWitness {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (base : Definition55FullOneLayerCMolecule N ell) (roots : Finset ℕ)
    {gamma : RawTrajectory d base.1.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau base.1 gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau (rerootFullC base roots).1 gamma where
  reduction :=
    { dimension_at_least_two := witness.reduction.dimension_at_least_two
      lowestLayerPositive := witness.reduction.lowestLayerPositive
      epsilon_pos := witness.reduction.epsilon_pos
      tau_pos := witness.reduction.tau_pos
      moleculeWellFormed := (rerootFullC base roots).1.wellFormed
      trajectoryAdmissible := witness.reduction.trajectoryAdmissible
      segmentPieceEquiv := witness.reduction.segmentPieceEquiv
      events :=
        { eventTime := witness.reduction.events.eventTime
          collisionEquiv := witness.reduction.events.collisionEquiv
          overlapEmbedding := witness.reduction.events.overlapEmbedding
          collision_time := witness.reduction.events.collision_time
          overlap_time := witness.reduction.events.overlap_time }
      collision_incidence := witness.reduction.collision_incidence
      overlap_incidence := witness.reduction.overlap_incidence
      parent_time_order := witness.reduction.parent_time_order
      sameLine_sameParticle := witness.reduction.sameLine_sameParticle
      layer_time := witness.reduction.layer_time }
  particleLines := witness.particleLines

private def originalWitness {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (base : Definition55FullOneLayerCMolecule N ell) (roots : Finset ℕ)
    {gamma : RawTrajectory d base.1.data.incidence.lineCount}
    (witness : TopologicalMoleculeWitness (epsilon := epsilon) tau (rerootFullC base roots).1 gamma) :
    TopologicalMoleculeWitness (epsilon := epsilon) tau base.1 gamma where
  reduction :=
    { dimension_at_least_two := witness.reduction.dimension_at_least_two
      lowestLayerPositive := witness.reduction.lowestLayerPositive
      epsilon_pos := witness.reduction.epsilon_pos
      tau_pos := witness.reduction.tau_pos
      moleculeWellFormed := base.1.wellFormed
      trajectoryAdmissible := witness.reduction.trajectoryAdmissible
      segmentPieceEquiv := witness.reduction.segmentPieceEquiv
      events :=
        { eventTime := witness.reduction.events.eventTime
          collisionEquiv := witness.reduction.events.collisionEquiv
          overlapEmbedding := witness.reduction.events.overlapEmbedding
          collision_time := witness.reduction.events.collision_time
          overlap_time := witness.reduction.events.overlap_time }
      collision_incidence := witness.reduction.collision_incidence
      overlap_incidence := witness.reduction.overlap_incidence
      parent_time_order := witness.reduction.parent_time_order
      sameLine_sameParticle := witness.reduction.sameLine_sameParticle
      layer_time := witness.reduction.layer_time }
  particleLines := witness.particleLines

/-- Changing only the original external root markers leaves the actual
BODY event unchanged at EVERY input, including exceptional inputs. The
actual path and every clock are definitionally the same; no flow-covariance
or stronger Footnote-7 assumption is inserted. -/
theorem actualTopologicalMoleculeEvent_rerootFullC_iff
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (base : Definition55FullOneLayerCMolecule N ell)
    (roots : Finset ℕ) (initial : Definition51FullConfiguration d N) :
    actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (rerootFullC base roots).1 initial ↔
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau base.1 initial :=
  ⟨fun ⟨witness⟩ => ⟨originalWitness base roots witness⟩,
    fun ⟨witness⟩ => ⟨rerootWitness base roots witness⟩⟩

/-- The same original bounded physical carrier after rerooting. Absence of
initial links and the exact component bounds are unchanged. -/
def rerootBoundedPhysicalC {N ell Lambda Gamma : ℕ}
    (base : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma)
    (roots : Finset ℕ) : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma :=
  ⟨⟨⟨(rerootFullC base.1.toFullOneLayerCMolecule roots).1, base.1.1.2⟩, base.1.2⟩, base.2⟩

/-- On ONE original input conull set, the already constructed actual
bounded reduction can be given ANY specified external root set. Each
conclusion uses that one marking, never an extra sum over markings. -/
theorem ae_exists_boundedPhysical_withRoots
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ), 1 ≤ ell → ∀ roots : Finset ℕ, roots ⊆ Finset.Icc 1 N →
        ∃ M : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma,
          M.1.1.1.data.IsFull ∧
          (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled M).labels.rootLabelSet
            M.1.1.1.data.layers = roots ∧
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M.1.1.1 initial := by
  filter_upwards [ae_exists_boundedFullPhysical_topologicalMolecule (N := N)
    hd positive Lambda Gamma capPositive tau] with initial existsM
  intro ell ellPositive roots included
  obtain ⟨base, full, _allRoots, event⟩ := existsM ell ellPositive
  refine ⟨rerootBoundedPhysicalC base roots, full,
    rerootFullC_rootLabelSet base.1.toFullOneLayerCMolecule roots included, ?_⟩
  exact (actualTopologicalMoleculeEvent_rerootFullC_iff hd positive Lambda Gamma tau.1
    base.1.toFullOneLayerCMolecule roots initial).mpr event

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
