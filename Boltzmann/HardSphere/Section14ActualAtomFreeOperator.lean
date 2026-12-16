module

public import Boltzmann.HardSphere.Section14ActualAtomFreeWeight
public import Boltzmann.HardSphere.Section14ActualAtomFreeReadback

/-!
# The complete actual atom-free native operator

The original signed weight remains inside the genuine raw fiber until
the output conull readback has been proved for every input. The native
weight law is then pulled back by the measure-preserving inverse free
shear. This is the operator producer used by the zero-atom orbit row.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualAtomFreeOperator

open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics Section5ActualAE.Topological
open Section14ActualAtomFreeWeight
open scoped NNReal

noncomputable section

private theorem ae_singleLine_geometricRawFiber
    {M : MoleculeData} [Subsingleton M.incidence.Line]
    (deleted : AllODeletedCMolecule M)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d M.incidence.lineCount ∂volume,
      ∀ density : Configuration d M.incidence.lineCount → ℝ,
        phaseFiberSumReal
          (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
          density output = density (configurationFreeTransport (-(tau.1 : ℝ)) output) := by
  letI : Subsingleton (Fin M.incidence.lineCount) :=
    ⟨fun first second => (Identity.equivFin (kind := CarrierKind.line)).symm.injective
      (Subsingleton.elim _ _)⟩
  let realization := geometricRealization deleted Identity.equivFin hd positive tau
  have trajectory :
      (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1) =ᵐ[volume]
        configurationFreeTransport (tau.1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
      with initial good
    have selected : realization.trajectory initial =
        (realization.certificate initial good).trajectory :=
      realization.extendTrajectory_eq_certificate (fun state _ => state) good
    change realization.trajectory initial tau.1 = configurationFreeTransport (tau.1 : ℝ) initial
    rw [selected]
    funext particle
    apply (realization.certificate initial good).particle_eq_freeTransport_initial_of_no_prior_collision
    intro time _ collision
    obtain ⟨other, _, event⟩ := collision
    exact event.discontinuities.distinct (Subsingleton.elim _ _)
  let free := configurationFreeTransportHomeomorph d M.incidence.lineCount (tau.1 : ℝ)
  have freeNull : ∀ bad : Set (Configuration d M.incidence.lineCount),
      volume bad = 0 → volume (configurationFreeTransport (tau.1 : ℝ) '' bad) = 0 := by
    intro bad null
    have image : configurationFreeTransport (tau.1 : ℝ) '' bad =
        configurationFreeTransport (-(tau.1 : ℝ)) ⁻¹' bad := by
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
    exact (measurePreserving_configurationFreeTransport (-(tau.1 : ℝ))).quasiMeasurePreserving.preimage_null null
  have fibers := ae_rawFiber_sum_congr_of_nullImages volume volume
    (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
    (configurationFreeTransport (tau.1 : ℝ)) trajectory
    (fun _ null => volume_image_alexanderModifiedFlow_of_null hd positive
      (allOGeometricGoverning deleted Identity.equivFin tau) tau.1 null) freeNull
  filter_upwards [fibers] with output same
  intro density
  refine (same density).trans ?_
  let initial : {initial // configurationFreeTransport (tau.1 : ℝ) initial = output} :=
    ⟨free.symm output, free.apply_symm_apply output⟩
  rw [tsum_eq_single initial]
  · rfl
  · intro other different
    exact (different (Subtype.ext (free.injective
      (other.property.trans (free.apply_symm_apply output).symm)))).elim

variable {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters fits)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) fits).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (H : Finset ℕ) (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) H)
private abbrev localM (part : Part split small H) :=
  definition514ActualComponentOneLayerMolecule (retained split small) H part

/-- On one genuine output conull set, the complete actual signed local
operator is inverse free transport before every real density. -/
theorem ae_actualAtomFree_nativeOperator
    (part : Part split small H)
    [IsEmpty (localM split small H part).molecule.data.incidence.Atom]
    [Subsingleton (localM split small H part).molecule.data.incidence.Line]
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (localM split small H part).molecule.data.incidence.lineCount ∂volume,
      ∀ density : Configuration d (localM split small H part).molecule.data.incidence.lineCount → ℝ,
        markedActualNativeLocalOperator split small H roots hd positive tau part density output =
          density (configurationFreeTransport (-(tau.1 : ℝ)) output) := by
  have raw := ae_singleLine_geometricRawFiber
    (markedActualDeletion split small H roots part) hd positive tau
  have weights := (measurePreserving_configurationFreeTransport (-(tau.1 : ℝ))).quasiMeasurePreserving.ae
    (ae_actualAtomFree_nativeWeight split small H roots part hd positive tau)
  filter_upwards [raw, weights] with output same weight
  intro density
  change phaseFiberSumReal _
    (fun initial => markedActualNativeLocalWeight split small H roots hd positive tau part initial * density initial)
    output = _
  rw [same, weight, one_mul]

end
end Boltzmann.HardSphere.Section14ActualAtomFreeOperator
