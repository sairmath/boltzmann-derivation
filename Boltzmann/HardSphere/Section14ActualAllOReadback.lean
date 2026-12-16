module

public import Boltzmann.HardSphere.Definition317ActualGeometricDynamics
public import Boltzmann.HardSphere.ParticleInitialFreeFlight
public import Boltzmann.HardSphere.ExtendedAESelectionIndependence
public import Boltzmann.HardSphere.AlexanderModifiedNullImages
public import Boltzmann.HardSphere.AlexanderSignedTransfer
public import Boltzmann.HardSphere.AlexanderMatchingLocalFlow
public import Boltzmann.Molecule.AllODeletionNormalForm

/-!
# The genuine all-O geometric source in native coordinates

When the original molecule has no C-atoms, its complete O-deletion
retains no enabled collision atom. The actual geometric governing
property is therefore false, with the original particle carrier and
clock unchanged. Its selected trajectory is free on its initial
conull set, for any number of physical lines.

Both forward-null image laws then identify the actual output raw fiber
before every signed input. This is the all-O source used by the signed
native marginal; its complete physical multiplier is retained there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAllOReadback

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal

noncomputable section

/-- The actual all-O governing decision has no enabled C-atom. The
deletion equivalence transports the original absence of C-atoms. -/
theorem actualAllO_geometricGoverning_false
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (noC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom ≠ .C)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} {epsilon : ℝ} (tau : PositiveLayerWidth)
    (query : ℝ≥0)
    (history : AdmissibleHistory d data.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    allOGeometricGoverning deleted labels tau query history pair = false := by
  apply Bool.eq_false_iff.mpr
  intro enabled
  obtain ⟨completed, _, atom, atomEnabled, _⟩ :=
    (allOGeometricGoverning_eq_true_iff deleted labels tau query history pair).mp enabled
  let sourceAtom := deleted.deletion.cAtomEquiv.symm ⟨atom, atomEnabled.1⟩
  exact noC sourceAtom.1 sourceAtom.2

/-- The actual selected all-O trajectory is free on the original
initial conull set, without any restriction on the particle count. -/
theorem ae_actualAllO_geometricTrajectory
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (noC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom ≠ .C)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0) :
    (fun initial => geometricTrajectory deleted labels hd positive tau initial query) =ᵐ[volume]
      configurationFreeTransport (query : ℝ) := by
  let realization := geometricRealization deleted labels hd positive tau
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial good
  have selected : realization.trajectory initial =
      (realization.certificate initial good).trajectory :=
    realization.extendTrajectory_eq_certificate (fun state _ => state) good
  change realization.trajectory initial query = configurationFreeTransport (query : ℝ) initial
  rw [selected]
  funext particle
  apply (realization.certificate initial good).particle_eq_freeTransport_initial_of_no_prior_collision
  intro time _ collision
  obtain ⟨other, normal, event⟩ := collision
  have distinct := event.discontinuities.distinct
  have enabled := ((realization.certificate initial good).exists_collisionAtPair_iff
    time distinct).mp ⟨normal, event⟩ |>.2
  have disabled := actualAllO_geometricGoverning_false deleted noC labels tau time
    ((realization.certificate initial good).history time)
    (distinctParticlePair particle other distinct)
  exact Bool.false_ne_true (disabled.symm.trans enabled)

/-- One output conull set reads the actual all-O raw fiber before all
signed densities, at the genuine inverse free shear. -/
theorem ae_actualAllO_phaseFiberSum
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (noC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom ≠ .C)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0) :
    ∀ᵐ output : Configuration d data.incidence.lineCount ∂volume,
      ∀ density : Configuration d data.incidence.lineCount → ℝ,
        phaseFiberSumReal
          (fun initial => geometricTrajectory deleted labels hd positive tau initial query)
          density output = density (configurationFreeTransport (-(query : ℝ)) output) := by
  let free := configurationFreeTransportHomeomorph d data.incidence.lineCount (query : ℝ)
  have freeNull : ∀ bad : Set (Configuration d data.incidence.lineCount),
      volume bad = 0 → volume (configurationFreeTransport (query : ℝ) '' bad) = 0 := by
    intro bad null
    have image : configurationFreeTransport (query : ℝ) '' bad =
        configurationFreeTransport (-(query : ℝ)) ⁻¹' bad := by
      ext output
      constructor
      · rintro ⟨initial, member, equal⟩
        change free initial = output at equal
        change free.symm output ∈ bad
        rw [← equal, free.symm_apply_apply]
        exact member
      · intro member
        change free.symm output ∈ bad at member
        exact ⟨free.symm output, member, free.apply_symm_apply output⟩
    rw [image]
    exact (measurePreserving_configurationFreeTransport (-(query : ℝ))).quasiMeasurePreserving.preimage_null null
  have fibers := ae_rawFiber_sum_congr_of_nullImages volume volume
    (fun initial => geometricTrajectory deleted labels hd positive tau initial query)
    (configurationFreeTransport (query : ℝ))
    (ae_actualAllO_geometricTrajectory deleted noC labels hd positive tau query)
    (fun _ null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted labels tau) query null) freeNull
  filter_upwards [fibers] with output same
  intro density
  refine (same density).trans ?_
  let initial : {initial // configurationFreeTransport (query : ℝ) initial = output} :=
    ⟨free.symm output, free.apply_symm_apply output⟩
  rw [tsum_eq_single initial]
  · rfl
  · intro other different
    exact (different (Subtype.ext (free.injective
      (other.property.trans (free.apply_symm_apply output).symm)))).elim

end
end Boltzmann.HardSphere.Section14ActualAllOReadback
