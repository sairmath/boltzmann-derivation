module

public import Boltzmann.HardSphere.Section5ActualAETopologicalGeometricGate
public import Boltzmann.Molecule.Definition317ActualRelativePrefixAE
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.HardSphere.CertifiedFiniteLocalCandidateUniqueness

/-!
# The body event has the actual geometric prescribed closed history

The actual molecule input is a literal coordinate projection of the full
physical input. Genericity and certificate statements are pulled back through
this projection. Genuine topological reduction supplies the forward collision
law; actual T caps supply the reverse geometric gate. Local uniqueness then
identifies the geometric representative through the CLOSED original endpoint.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- Any conull set in the original molecule particle chart pulls back to
a full-input conull set. The input is exactly time zero of the actual path. -/
theorem ae_moleculePartialTrajectory_initial_of_ae
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (M : Definition53OneLayerCMolecule N ell)
    {predicate : Configuration d M.data.incidence.lineCount → Prop}
    (almost : ∀ᵐ point ∂volume, predicate point) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      predicate (moleculePartialTrajectory hd positive Lambda Gamma M initial 0) := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d M.particleSet)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d M.particleSet)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv
    d M.particleSet).quasiMeasurePreserving
  have subset := (measurePreserving_definition51SubsetConfigurationEquiv
    d M.particleSet).quasiMeasurePreserving.comp (MeasureTheory.QuasiMeasurePreserving.fst split)
  have labels := (volume_measurePreserving_piCongrLeft
    (fun _ : Fin M.data.incidence.lineCount => PhasePoint d)
    M.lineToSubsetIndexEquiv.symm).quasiMeasurePreserving
  have result := (labels.comp subset).ae almost
  filter_upwards [result] with initial result
  convert result using 1
  rw [moleculePartialTrajectory_zero]
  congr 1
  apply Equiv.ext
  intro state
  funext particle
  simp [finiteLabelConfigurationEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

private theorem ae_C_selected_history
    {d : ℕ} {data : MoleculeData} (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (labels : NormalizedLineLabeling data.incidence) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        let selected := (alexanderModifiedDynamicsRegularRealization hd positive
          (section5CausalReplayGoverning labels)).trajectory initial
        ∃ actual : AssociatedTopologicalReduction data epsilon selected tau.1,
          actual.lineParticleEquiv = labels ∧
          ∀ query ≤ associatedTransportTime data tau.1, ∀ particle,
            selected query particle = gamma query particle := by
  let deletion := AllODeletion.done data wf onlyC
  have labelsEq : deletion.transportNormalizedLineLabeling labels = labels := by
    apply Equiv.ext
    intro line
    rfl
  have selected := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deletion hd positive tau lowest labels wf.definition73AtomBranchPresentationFamily
    wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [selected] with initial selected
  intro gamma r initialized named
  obtain ⟨_outside, actual, actualNamed, _domain, same⟩ := selected gamma r initialized named
  simp only [labelsEq] at actual actualNamed same
  exact ⟨actual, actualNamed, same⟩

/-- For a fixed original molecule and width, ONE full-input conull set
identifies the exact-body event's actual subset path with the geometric
prescribed representative on the original closed time interval. No strong
Footnote-7 event or flow-equality premise is required. -/
theorem ae_topologicalMolecule_geometric_history
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth)
    (M : Definition53OneLayerCMolecule N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M initial →
      ∀ query ≤ tau.1,
        (alexanderModifiedDynamicsRegularRealization hd positive
          (definition317GeometricGoverning (data := M.data) tau.1 Identity.equivFin)).trajectory
            (moleculePartialTrajectory hd positive Lambda Gamma M initial 0) query =
        moleculePartialTrajectory hd positive Lambda Gamma M initial query := by
  let old := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (data := M.data) Identity.equivFin :
      ModifiedGoverningProperty d M.data.incidence.lineCount epsilon)
  let new := alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning (data := M.data) tau.1 Identity.equivFin :
      ModifiedGoverningProperty d M.data.incidence.lineCount epsilon)
  have lowest : 1 ≤ M.data.layers.bounds.ellLo := by
    rw [M.lowestLayer_eq]
    exact M.layer_positive
  have oldHistory := ae_C_selected_history M.wellFormed M.isCMolecule
    hd positive tau lowest Identity.equivFin
  have geometry := Definition317ActualRelativePrefix.ae_actualReduction_geometricPrefix
    M.wellFormed.parentAcyclic.definition73AtomLinearization M.wellFormed M.isCMolecule
    Identity.equivFin M.wellFormed.definition73AtomBranchPresentationFamily (by omega : 0 < d) positive tau
  filter_upwards [ae_moleculePartialTrajectory_initial_of_ae hd positive Lambda Gamma M oldHistory,
    ae_moleculePartialTrajectory_initial_of_ae hd positive Lambda Gamma M geometry,
    ae_moleculePartialTrajectory_initial_of_ae hd positive Lambda Gamma M
      (measure_eq_zero_iff_ae_notMem.mp
        (volume_alexanderDynamicalExceptionalSet (d := d) (N := M.data.incidence.lineCount) positive)),
    ae_allTopologicalMolecules_collision_of_geometricPrefix hd positive Lambda Gamma capPositive]
    with initial selected geometry outside reverse
  intro event
  obtain ⟨witness⟩ := event
  let gamma := moleculePartialTrajectory hd positive Lambda Gamma M initial
  let input := gamma 0
  obtain ⟨actual, named, same⟩ := selected gamma witness.reduction rfl witness.lineParticleEquiv_eq
  have actualGeometry := geometry (old.trajectory input) actual (old.trajectory_zero input) named
  let oldCertificate := old.certificate input outside
  let newCertificate := new.certificate input outside
  have oldSelected : old.trajectory input = oldCertificate.trajectory :=
    old.extendTrajectory_eq_certificate _ outside
  have sameSource : TrajectoryPrefixEquivalent tau.1 oldCertificate.trajectory gamma := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    funext particle
    exact (congrFun (congrFun oldSelected.symm query) particle).trans
      (same query ((M.associatedTransportTime_eq tau.1).symm ▸ bounded) particle)
  have regular := oldCertificate.regularTrajectoryOn_of_notMem_exceptional outside tau.1
  have collisions : ∀ query : ℝ≥0, query < tau.1 → ∀ pair,
      ParticlePairCollisionAt epsilon oldCertificate.trajectory query pair ↔
        ModifiedCollisionEnabledAt (definition317GeometricGoverning (data := M.data) tau.1 Identity.equivFin)
          oldCertificate.trajectory regular.admissible query pair := by
    intro query before pair
    constructor
    · intro collision
      refine ⟨collision.precollisional, ?_⟩
      rw [definition317GeometricGoverning_eq_true_iff]
      have enabled := (actual.section5_particlePairCollision_iff_completedBeforeGate query
        ((M.associatedTransportTime_eq tau.1).symm ▸ before.le) pair).mp
          (oldSelected.symm ▸ collision) |>.2
      rw [named] at enabled
      refine ⟨actual.completedBefore query, ?_, enabled⟩
      change Definition317GeometricPrefix (epsilon := epsilon) tau.1 Identity.equivFin
        (restrictTrajectory oldCertificate.trajectory query) (actual.completedBefore query)
      simpa only [oldSelected] using actualGeometry query
        ((M.associatedTransportTime_eq tau.1).symm ▸ before.le)
    · rintro ⟨precollision, enabled⟩
      obtain ⟨completed, geometric, gate⟩ :=
        (definition317GeometricGoverning_eq_true_iff _ _ _ _ _).mp enabled
      change Definition317GeometricPrefix (epsilon := epsilon) tau.1 Identity.equivFin
        (restrictTrajectory oldCertificate.trajectory query) completed at geometric
      have histories : restrictTrajectory oldCertificate.trajectory query =
          restrictTrajectory gamma query := by
        funext time
        exact trajectoryPrefixEquivalent_iff.mp sameSource time.1 (time.2.2.trans before.le)
      have geometric' : Definition317GeometricPrefix (epsilon := epsilon) tau.1 Identity.equivFin
          (restrictTrajectory gamma query) completed := by
        simpa only [← histories] using geometric
      have read := trajectoryPrefixEquivalent_iff.mp sameSource query before.le
      have pre : ParticlePairPrecollisionalAt epsilon gamma query pair := by
        obtain ⟨first, second, normal, pairEq, contact⟩ := precollision
        refine ⟨first, second, normal, pairEq, contact.1, ?_⟩
        simpa only [read] using contact.2
      have collision := reverse ell M tau.1 query ⟨witness⟩ completed geometric' pair gate pre
      obtain ⟨first, second, normal, pairEq, collision⟩ := collision
      exact ⟨first, second, normal, pairEq,
        (sameSource.collisionAtPair_iff_of_lt before epsilon first second normal).mpr collision⟩
  have equal := newCertificate.prefixEquivalent_of_localGoverningLaws
    (newCertificate.regularTrajectoryOn_of_notMem_exceptional outside tau.1)
    regular oldCertificate.initial collisions (by
      intro particle query before disabled
      apply oldCertificate.originalFreeFlightTrajectory particle query
      intro originalCollision
      obtain ⟨partner, normal, collision⟩ :=
        (oldCertificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt particle query).mpr originalCollision
      have actualCollision : ParticlePairCollisionAt epsilon oldCertificate.trajectory query
          (distinctParticlePair particle partner collision.precollisional.1) :=
        ⟨particle, partner, normal, rfl, collision⟩
      exact disabled ⟨partner, collision.precollisional.1, (collisions query before _).mp actualCollision⟩)
  have newSelected : new.trajectory input = newCertificate.trajectory :=
    new.extendTrajectory_eq_certificate (fun point _ => point) outside
  intro query bounded
  exact (congrFun newSelected query).trans
    ((trajectoryPrefixEquivalent_iff.mp equal query bounded).trans
      (trajectoryPrefixEquivalent_iff.mp sameSource query bounded))

end
end Boltzmann.HardSphere.Section5ActualAE
