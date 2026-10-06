module

public import Boltzmann.HardSphere.Section5ActualAEPartialDynamics
public import Boltzmann.HardSphere.ParticleInitialFreeFlight
public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction
public import Boltzmann.HardSphere.Section5ActualAEClusterSupport
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight

/-!
# The actual atom-free BODY event

For the atom-free single-line clusters of the native zero term, the
selected partial dynamics are free on the original initial conull set.
The explicit regular assembly constructs their complete reduction.
Single-particle coordinates also prove the original particle-line reader
and Footnote 7. No actual molecule event is assumed as a producer input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAtomFreeBody

open Classical MeasureTheory Boltzmann.Molecule
open Section5ActualAE
open Section5ActualAE.Topological (paperOrderedContactEvent)
open scoped NNReal
open scoped BigOperators

noncomputable section

/-- The actual selected subset trajectory produces the original
atom-free BODY event, including its particle reader and Footnote 7. -/
theorem ae_actualMoleculeEvent_atomFree
    {N ell d : ℕ} (M : Definition53OneLayerCMolecule N ell)
    [IsEmpty M.data.incidence.Atom] [Subsingleton M.data.incidence.Line]
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualMoleculeEvent hd positive Lambda Gamma tau.1 M initial := by
  letI : Subsingleton (Fin M.data.incidence.lineCount) :=
    ⟨fun first second => (Identity.equivFin (kind := CarrierKind.line)).symm.injective
      (Subsingleton.elim _ _)⟩
  letI : Subsingleton (Fin (Fintype.card (Definition51SubsetLabel M.particleSet))) :=
    ⟨fun first second => M.lineToSubsetIndexEquiv.symm.injective (Subsingleton.elim _ _)⟩
  letI : IsEmpty (DistinctParticlePair M.data.incidence.lineCount) := ⟨fun pair => by
    rcases pair with ⟨pair, different⟩
    induction pair using Sym2.inductionOn with
    | _ first second => exact different (Sym2.mk_isDiag_iff.mpr (Subsingleton.elim _ _))⟩
  filter_upwards [ae_allSubset_certificates hd positive Lambda Gamma]
    with initial certificates
  obtain ⟨certificate, selected, _regular⟩ := certificates M.particleSet
  have subsetFree (query : ℝ≥0) : certificate.trajectory query =
      configurationFreeTransport (query : ℝ)
        (definition51SubsetConfigurationEquiv d M.particleSet
          (definition51RestrictConfiguration M.particleSet initial)) := by
    funext particle
    apply certificate.particle_eq_freeTransport_initial_of_no_prior_collision
    intro time _ collision
    obtain ⟨other, _, event⟩ := collision
    exact event.discontinuities.distinct (Subsingleton.elim _ _)
  have partialFree (query : ℝ≥0) :
      moleculePartialTrajectory hd positive Lambda Gamma M initial query =
        configurationFreeTransport (query : ℝ)
          (moleculePartialTrajectory hd positive Lambda Gamma M initial 0) := by
    rw [moleculePartialTrajectory_zero]
    unfold moleculePartialTrajectory
    rw [← selected, subsetFree]
    rfl
  let path := M.wellFormed.linePathWellFormed
  let start := moleculePartialTrajectory hd positive Lambda Gamma M initial 0
  let localState : Definition73AllEdgeRealAssociatedVariables d M.data.incidence :=
    (fun edge => start (M.data.incidence.lineOfEdge edge).val, fun _ => 0)
  let origin : ℝ := ((M.data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let state := definition73AllEdgeClockOriginMeasurableEquiv origin localState
  let presentations : M.data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => isEmptyElim atom
  have contacts : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon :=
    fun atom => isEmptyElim atom
  have domain : state.2 ∈ definition73RealAssociatedTimeDomain M.data.layers tau :=
    ⟨fun atom => isEmptyElim atom, fun parent => isEmptyElim parent⟩
  have injective : Function.Injective state.2 := fun atom => isEmptyElim atom
  have lowest : 1 ≤ M.data.layers.bounds.ellLo :=
    M.lowestLayer_eq.symm ▸ M.layer_positive
  have assembled : path.definition73AssembledTrajectory
      Identity.equivFin localState.1 localState.2 =
        moleculePartialTrajectory hd positive Lambda Gamma M initial := by
    funext query particle
    obtain ⟨line, rfl⟩ := (Identity.equivFin (kind := CarrierKind.line)).surjective particle
    have emptyLine : M.data.incidence.edgeForm (path.lineEnds.bottomEndOf line).1 = .emptyEnd := by
      rcases path.formsPath line with empty | ⟨_, _, atom, _⟩
      · exact empty.1
      · exact isEmptyElim atom
    rw [path.definition73AssembledTrajectory_line,
      path.definition73LinePhasePath_of_empty line emptyLine, partialFree]
    change Kinetic.freeTransport (query : ℝ)
      (start (M.data.incidence.lineOfEdge (path.lineEnds.bottomEndOf line).1).val) = _
    rw [path.lineEnds.lineOfEdge_bottomEndOf]
    rfl
  have reduction : AssociatedTopologicalReduction M.data epsilon
      (path.definition73AssembledTrajectory Identity.equivFin localState.1 localState.2) tau.1 := by
    simpa only [state, origin, MeasurableEquiv.symm_apply_apply] using
      M.wellFormed.definition73AssembledGeneralAssociatedReduction hd lowest
        Identity.equivFin presentations tau positive state contacts domain injective
  have actualReduction := assembled ▸ reduction
  exact ⟨⟨actualReduction, fun _ => Subsingleton.elim _ _, fun _ pair => isEmptyElim pair⟩⟩

/-- Each original reconstructed cluster has its actual BODY event on a
common initial conull set, including the still-present single-line cluster. -/
theorem ae_clusterSupportIndicator_atomFree
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    [IsEmpty M.molecule.data.incidence.Atom] [Subsingleton M.molecule.data.incidence.Line]
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    Section5ActualAE.Topological.clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 =ᵐ[volume]
      fun _ => 1 := by
  have each (cluster : Definition57ExactCluster M.molecule) :
      ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
          (boundary.clusters.molecule cluster) initial := by
    let localM := boundary.clusters.molecule cluster
    letI : IsEmpty localM.data.incidence.Atom := ⟨fun atom =>
      isEmptyElim ((boundary.clusters.realizes cluster).cAtomEquiv
        ⟨atom, localM.isCMolecule atom⟩).1.1⟩
    letI : Subsingleton localM.data.incidence.Line := ⟨fun first second =>
      (boundary.clusters.realizes cluster).lineEquiv.injective
        (Subtype.ext (Subsingleton.elim _ _))⟩
    exact (ae_actualMoleculeEvent_atomFree localM hd positive Lambda Gamma tau).mono
      (fun _ event => actualTopologicalMoleculeEvent_of_footnoteEvent hd positive event)
  filter_upwards [ae_all_iff.mpr each] with initial events
  unfold Section5ActualAE.Topological.clusterSupportIndicator
  exact Finset.prod_eq_one (fun cluster _ => ite_eq_left (events cluster))

/-- BODY and the full original ordered-contact factor are one AE at zero
atoms. BODY is proved from the actual selected trajectories above. -/
theorem ae_bodyOrderedWeight_atomFree
    {N ell d : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactPaperOAtomIndexing M)
    [IsEmpty M.molecule.data.incidence.Atom] [Subsingleton M.molecule.data.incidence.Line]
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    (fun initial : Definition51FullConfiguration d N =>
      Section5ActualAE.Topological.clusterSupportIndicator M boundary hd positive Lambda Gamma tau.1 initial *
        definition57PropositionIndicator
          (paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index initial)) =ᵐ[volume]
      fun _ => 1 := by
  have contacts (initial : Definition51FullConfiguration d N) :
      paperOrderedContactEvent M boundary hd positive Lambda Gamma tau.1 index initial := by
    refine ⟨{
      interaction := fun atom => isEmptyElim atom
      overlapTime := fun atom => isEmptyElim atom
      actualPrecollision := fun atom => isEmptyElim atom }, ?_⟩
    intro atom
    exact isEmptyElim atom
  filter_upwards [ae_clusterSupportIndicator_atomFree M boundary hd positive Lambda Gamma tau]
    with initial body
  rw [body, (definition57PropositionIndicator_eq_one_iff _).mpr (contacts initial), mul_one]

end
end Boltzmann.HardSphere.Section14ActualAtomFreeBody
