module

public import Boltzmann.Molecule.Section5ActualLayerTrajectory
public import Boltzmann.Molecule.ActualCollisionWordUniformThirdLineNullity
public import Boltzmann.Molecule.AssociatedReductionPhysicalQueryCollisionWord

/-!
# One original initial-volume set for every actual selected layer replay

Locked source: the supported physical composition (5.92)--(5.94),
arXiv:2408.07818v3, pp.58--59. The native local initial configuration is
read from the same actual source trajectory at the actual layer boundary.
Its Alexander good-state condition is derived on ONE ordinary original
all-initial conull set, before every source certificate, associated
reduction, layer and local normalized chart is quantified.

Finite-coordinate projection is only quasi-measure-preserving. The real
physical clock charts and every finite actual collision word pull the
projected null set back on their actual sources. The original reduction
constructs its query word, so no measurable reduction/flow selection or
initial/query preservation law is assumed. The conclusion remains for
C-only source reductions; mixed sources require their actual all-O deletion
correspondence. No statement at every fixed root is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory MeasureTheory.Measure Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Finite physical coordinate restriction pulls back every volume-null set. -/
theorem configuration_restrict_quasiMeasurePreserving
    {d N K : ℕ} (embedding : Fin K ↪ Fin N) :
    QuasiMeasurePreserving (fun phases : Configuration d N => fun i => phases (embedding i))
      volume volume := by
  classical
  let p : Fin N → Prop := fun i => i ∈ Set.range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) p
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => (volume : Measure (PhasePoint d))) p
  letI : Fintype (Set.range embedding) := Subtype.fintype p
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft (fun _ : Fin K => PhasePoint d) index.symm
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin K => PhasePoint d) index.symm
  have projected := quasiMeasurePreserving_fst.comp splitPreserving.quasiMeasurePreserving
  have result := renamePreserving.quasiMeasurePreserving.comp projected
  convert result using 1 <;> try rfl
  funext phases particle
  have read := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin K => PhasePoint d) index.symm ((split phases).1) (index particle)
  rw [Equiv.symm_apply_apply] at read
  exact read.symm

private theorem ae_all_subconfigurations_good
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) :
    ∀ᵐ phases : Configuration d N ∂volume,
      ∀ K : ℕ, ∀ embedding : Fin K ↪ Fin N,
        (fun particle => phases (embedding particle)) ∉ alexanderDynamicalExceptionalSet d K epsilon := by
  apply ae_all_iff.mpr
  intro K
  apply ae_all_iff.mpr
  intro embedding
  exact (configuration_restrict_quasiMeasurePreserving embedding).ae
    (measure_eq_zero_iff_ae_notMem.mp (volume_alexanderDynamicalExceptionalSet positive))

private theorem ae_actual_physical_query
    {d : ℕ} (data : MoleculeData) (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau query : ℝ≥0) (bounded : query ≤ associatedTransportTime data tau)
    (property : Configuration d data.incidence.lineCount → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 = initial → property (gamma query) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
  have each (labels : NormalizedLineLabeling data.incidence) :
      ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
        ∀ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
          definition73PhysicalLineClockMeasurableEquiv labels origin initial ∈
              (definition73ActualCollisionWordBranch positive word).source →
            property ((definition73PhysicalLineClockMeasurableEquiv labels
              ((query : ℝ) + origin)).symm
                (definition73ActualCollisionWordBranch positive word
                  (definition73PhysicalLineClockMeasurableEquiv labels origin initial))) := by
    have outputGood :=
      (measurePreserving_definition73PhysicalLineClockMeasurableEquiv_symm
        (d := d) labels ((query : ℝ) + origin)).quasiMeasurePreserving.ae almost
    have words := ae_definition73ActualCollisionWordBranch_all_preserve hd positive _ outputGood
    exact (measurePreserving_definition73PhysicalLineClockMeasurableEquiv
      (d := d) labels origin).quasiMeasurePreserving.ae words
  filter_upwards [ae_all_iff.mpr each] with initial good
  intro gamma r initialEq
  obtain ⟨word, _length, source, output⟩ :=
    r.absoluteClock_physicalQuery_boundedCollisionWord query ⟨zero_le, bounded⟩
  rw [initialEq] at source output
  have result := good r.lineParticleEquiv word source
  change property ((definition73PhysicalLineClockMeasurableEquiv r.lineParticleEquiv
    ((query : ℝ) + r.realClockOrigin)).symm (definition73ActualCollisionWordBranch r.epsilon_pos word
      (definition73PhysicalLineClockMeasurableEquiv r.lineParticleEquiv r.realClockOrigin initial))) at result
  rw [← output, MeasurableEquiv.symm_apply_apply] at result
  exact result

/-- One ordinary ALL-initial conull set gives the actual selected native
layer replay identity for every compatible original certified C-trajectory,
all its layers and every local normalized chart. The local good-state
condition is proved uniformly rather than imposed at the layer input. -/
theorem ae_actualCertifiedReduction_all_nativeLayer_selectedReplay
    {d : ℕ} (data : MoleculeData) (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (onlyC : data.IsCMolecule) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
        (source : ModifiedDynamicsCertificate epsilon Pro initial)
        (r : AssociatedTopologicalReduction data epsilon source.trajectory tau.1),
        r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau →
        ∀ (layer : AtomLayer data.layers.bounds)
          (labels : NormalizedLineLabeling (data.layerCutMoleculeData r.moleculeWellFormed layer).incidence),
          let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
          let embedding := MoleculeData.Section5LayerCutGoverning.particleEmbedding
            data r.moleculeWellFormed layer labels r.lineParticleEquiv
          let localInitial := fun particle => source.trajectory start (embedding particle)
          ∀ time ≤ tau.1, ∀ particle,
            ((alexanderModifiedDynamicsRegularRealization r.dimension_at_least_two r.epsilon_pos
              (section5CausalReplayGoverning labels)).trajectory localInitial) time particle =
                source.trajectory (time + start) (embedding particle) := by
  have layers (layer : AtomLayer data.layers.bounds) :
      ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
        ∀ (gamma : RawTrajectory d data.incidence.lineCount)
          (_r : AssociatedTopologicalReduction data epsilon gamma tau.1),
          gamma 0 = initial → ∀ K : ℕ, ∀ embedding : Fin K ↪ Fin data.incidence.lineCount,
            (fun particle => gamma
              (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1) (embedding particle)) ∉
                alexanderDynamicalExceptionalSet d K epsilon := by
    have bound : ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1 ≤
        associatedTransportTime data tau.1 := by
      have indices : layer.1 - data.layers.bounds.ellLo ≤
          data.layers.bounds.ellHi - data.layers.bounds.ellLo + 1 := by
        have := AtomLayer.le_upper layer
        omega
      unfold associatedTransportTime associatedLayerCount
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast indices) zero_le
    exact ae_actual_physical_query data hd positive tau.1 _ bound _ (ae_all_subconfigurations_good positive)
  filter_upwards [ae_all_iff.mpr layers] with initial good
  intro Pro source r domain layer labels
  apply AssociatedTopologicalReduction.Section5LocalLayerTrajectory.actualCertifiedReduction_nativeLayer_selectedReplay
    source r domain onlyC layer labels
  exact good layer source.trajectory r source.initial _ _

/-- Transfer an ordinary conull property to a prescribed particle subset
at a fixed bounded physical query of EVERY actual reduction. The original
collision-word branches and particle projection supply the pullback; no
selected-flow equality, boundary genericity or support identity is assumed. -/
theorem ae_actualReduction_physicalQuery_restrict
    {d K : ℕ} (data : MoleculeData) (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau query : ℝ≥0) (bounded : query ≤ associatedTransportTime data tau)
    (embedding : Fin K ↪ Fin data.incidence.lineCount)
    (property : Configuration d K → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 = initial → property (fun particle => gamma query (embedding particle)) :=
  ae_actual_physical_query data hd positive tau query bounded
    (fun phases => property (fun particle => phases (embedding particle)))
    ((configuration_restrict_quasiMeasurePreserving embedding).ae almost)

end
end Boltzmann.Molecule
