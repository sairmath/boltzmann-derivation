module

public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility
public import Boltzmann.Molecule.AssociatedReductionPhysicalNullImage
public import Boltzmann.Molecule.FiniteCollisionReachabilityPartition

/-!
# Forward null images of the actual AE cluster product on its full support

Every cluster's genuine reduction gives a finite collision path at the
requested closed-window query. The original disjoint line partition combines
these paths, retaining all lines and their common absolute clock. Thus the
actual product has the forward null-image property on ALL first-factor
support, including inputs with simultaneous collisions in different clusters.
No global mixed reduction or input genericity is needed for this conclusion.
Only the body reduction and its physical particle naming are used; the
stronger event is retained below as a backwards-compatible consumer.
The trajectory and event here are the actual selected AE subset objects,
with no legacy total dynamics realization. Existing pointwise finite-path
and collision null-image results supply the proof; no later analytic
estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) {tau : ℝ≥0}

private def linePartition :
    (Σ cluster : Definition57ExactCluster M.molecule,
      (boundary.clusters.molecule cluster).data.incidence.Line) ≃ M.molecule.data.incidence.Line :=
  (Equiv.sigmaCongrRight fun cluster => (boundary.clusters.realizes cluster).lineEquiv).trans
    (Equiv.sigmaFiberEquiv (definition57ExactClusterOfLine M.molecule))

/-- At any original closed-window query, the actual supported cluster
product is reached from its actual initial configuration by finite genuine
C-steps in the SAME original absolute-clock line coordinates. -/
theorem physicalClusterProduct_finiteCollisionReachability_of_topological
    (initial : Definition51FullConfiguration d N)
    (witnesses : ∀ cluster : Definition57ExactCluster M.molecule,
      Topological.ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial)
    (query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau) :
    let origin : ℝ := ((ell : ℝ) - 1) * (tau : ℝ)
    let product := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (definition73PhysicalLineClockMeasurableEquiv Identity.equivFin origin (product 0))
      (definition73PhysicalLineClockMeasurableEquiv Identity.equivFin
        ((query : ℝ) + origin) (product query)) := by
  dsimp only
  apply definition73ActualCollision_reflTransGen_of_partition
    (fun cluster => (boundary.clusters.molecule cluster).data.incidence) (linePartition M boundary)
  intro cluster
  let witness := witnesses cluster
  have actualWindow : query ∈ associatedReductionTimeWindow (boundary.clusters.molecule cluster).data tau := by
    simpa only [associatedReductionTimeWindow,
      Definition53OneLayerCMolecule.associatedTransportTime_eq] using inWindow
  have path := witness.reduction.absoluteClock_physicalQuery_finiteCollisionReachability query actualWindow
  rw [witness.reduction.absoluteBottom_eq_physicalLineClock] at path
  have origin : witness.reduction.realClockOrigin = ((ell : ℝ) - 1) * (tau : ℝ) := by
    change (((boundary.clusters.molecule cluster).data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ) = _
    rw [(boundary.clusters.molecule cluster).lowestLayer_eq]
  have labels (line : (boundary.clusters.molecule cluster).data.incidence.Line) :
      witness.reduction.lineParticleEquiv line = Identity.equivFin line :=
    DFunLike.congr_fun witness.lineParticleEquiv_eq line
  have inputRead : definition73PhysicalLineClockMeasurableEquiv witness.reduction.lineParticleEquiv
      witness.reduction.realClockOrigin
      (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial 0) =
      (fun line => Kinetic.freeTransport (-(((ell : ℝ) - 1) * (tau : ℝ)))
        (moleculePartialTrajectory hd positive Lambda Gamma (boundary.clusters.molecule cluster) initial 0
          (Identity.equivFin line))) := by
    funext line
    rw [definition73PhysicalLineClockMeasurableEquiv_apply, origin, labels]
  rw [inputRead] at path
  simpa only [definition73PhysicalLineClockMeasurableEquiv_apply, origin, labels,
    linePartition, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply, physicalClusterProductTrajectory_cluster] using path

/-- The normalized output image of an arbitrary outer-null initial set
under the SAME actual product is null on every actual cluster support.
The assertion covers all physical inputs and all cluster witnesses; it
does not assume the AE mixed-reduction producer at exceptional inputs. -/
theorem volume_physicalClusterProduct_topological_supported_image_eq_zero
    (query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau)
    (exceptional : Set (Configuration d M.molecule.data.incidence.lineCount))
    (null : volume exceptional = 0) :
    volume {output : Configuration d M.molecule.data.incidence.lineCount |
      ∃ initial : Definition51FullConfiguration d N,
        (∀ cluster : Definition57ExactCluster M.molecule,
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial) ∧
        physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial 0 ∈ exceptional ∧
        output = physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial query} = 0 := by
  let origin : ℝ := ((ell : ℝ) - 1) * (tau : ℝ)
  let inputChart : Configuration d M.molecule.data.incidence.lineCount ≃ᵐ
      Definition73LinePhaseConfiguration d M.molecule.data.incidence :=
    definition73PhysicalLineClockMeasurableEquiv Identity.equivFin origin
  let outputChart : Configuration d M.molecule.data.incidence.lineCount ≃ᵐ
      Definition73LinePhaseConfiguration d M.molecule.data.incidence :=
    definition73PhysicalLineClockMeasurableEquiv Identity.equivFin ((query : ℝ) + origin)
  let reached := {output : Definition73LinePhaseConfiguration d M.molecule.data.incidence |
    ∃ initial ∈ inputChart '' exceptional,
      Relation.ReflTransGen (Definition73ActualCollisionStep epsilon) initial output}
  have inputNull : volume (inputChart '' exceptional) = 0 := by
    rw [inputChart.image_eq_preimage_symm]
    exact (measurePreserving_definition73PhysicalLineClockMeasurableEquiv_symm
      (d := d) Identity.equivFin origin).quasiMeasurePreserving.preimage_null null
  have reachedNull : volume reached = 0 :=
    volume_definition73ActualCollision_reflTransGen_image_eq_zero (by omega : 0 < d) positive _ inputNull
  have outputNull : volume (outputChart ⁻¹' reached) = 0 :=
    (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
      (d := d) Identity.equivFin ((query : ℝ) + origin)).quasiMeasurePreserving.preimage_null reachedNull
  apply measure_mono_null (t := outputChart ⁻¹' reached) ?_ outputNull
  rintro output ⟨initial, supported, bad, rfl⟩
  refine ⟨inputChart (physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial 0),
    ⟨_, bad, rfl⟩, ?_⟩
  exact physicalClusterProduct_finiteCollisionReachability_of_topological M boundary hd positive Lambda Gamma initial
    (fun cluster => Classical.choice (supported cluster)) query inWindow

/-- Retain the original stronger-event interface by forgetting only its
unused additional Footnote-7 field before applying the same finite-path proof. -/
theorem physicalClusterProduct_finiteCollisionReachability
    (initial : Definition51FullConfiguration d N)
    (witnesses : ∀ cluster : Definition57ExactCluster M.molecule,
      ActualMoleculeWitness hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial)
    (query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau) :
    let origin : ℝ := ((ell : ℝ) - 1) * (tau : ℝ)
    let product := physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial
    Relation.ReflTransGen (Definition73ActualCollisionStep epsilon)
      (definition73PhysicalLineClockMeasurableEquiv Identity.equivFin origin (product 0))
      (definition73PhysicalLineClockMeasurableEquiv Identity.equivFin
        ((query : ℝ) + origin) (product query)) :=
  physicalClusterProduct_finiteCollisionReachability_of_topological M boundary hd positive Lambda Gamma initial
    (fun cluster => (witnesses cluster).toTopological) query inWindow

/-- The earlier stronger-event null-image theorem keeps its exact statement.
It is now a support inclusion into the proved body-event null-image theorem. -/
theorem volume_physicalClusterProduct_supported_image_eq_zero
    (query : ℝ≥0) (inWindow : query ∈ Set.Icc 0 tau)
    (exceptional : Set (Configuration d M.molecule.data.incidence.lineCount))
    (null : volume exceptional = 0) :
    volume {output : Configuration d M.molecule.data.incidence.lineCount |
      ∃ initial : Definition51FullConfiguration d N,
        (∀ cluster : Definition57ExactCluster M.molecule,
          actualMoleculeEvent hd positive Lambda Gamma tau (boundary.clusters.molecule cluster) initial) ∧
        physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial 0 ∈ exceptional ∧
        output = physicalClusterProductTrajectory M boundary hd positive Lambda Gamma initial query} = 0 := by
  apply measure_mono_null ?_
    (volume_physicalClusterProduct_topological_supported_image_eq_zero M boundary hd positive Lambda Gamma
      query inWindow exceptional null)
  rintro output ⟨initial, supported, bad, same⟩
  exact ⟨initial, fun cluster =>
    actualTopologicalMoleculeEvent_of_footnoteEvent hd positive (supported cluster), bad, same⟩

end
end Boltzmann.HardSphere.Section5ActualAE
