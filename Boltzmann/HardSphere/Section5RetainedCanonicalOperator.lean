module

public import Boltzmann.HardSphere.Section5RetainedCanonicalGeometricUpdate
public import Boltzmann.HardSphere.Section5RetainedCanonicalWeight

/-!
# The source retained factor on its own actual geometric fibers

The constructed retained molecule supplies its complete paper weight, sign,
and actual geometric flow. The complete original AL-prime factor is displayed
explicitly. Both genuine null-image laws upgrade input AE comparison to one
output conull set before all densities, retaining every raw preimage.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The existing injected geometric flow has null images in the original
full physical coordinates, including all complementary coordinates. -/
theorem canonicalGeometricUpdate_null_image (query : ℝ≥0)
    (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (canonicalGeometricUpdate M deleted bounds hd positive tau query '' bad) = 0 := by
  let chart := definition51FullConfigurationMeasurableEquiv d N
  have preserving := measurePreserving_definition51FullConfigurationEquiv d N
  have inputNull : volume (chart '' bad) = 0 := by
    rw [chart.image_eq_preimage_symm]
    exact (preserving.symm chart).quasiMeasurePreserving.preimage_null null
  have imageNull := Section15StructuralEngine.Section5GeometricSourceNullImages.volume_injectedFlow_image_of_null
    deleted Identity.equivFin hd positive tau query (canonicalPhysicalInputEmbedding M bounds)
    (chart '' bad) inputNull
  apply measure_mono_null ?_ (preserving.quasiMeasurePreserving.preimage_null imageNull)
  rintro output ⟨initial, inBad, rfl⟩
  exact ⟨chart initial, ⟨initial, inBad, rfl⟩, (chart.apply_symm_apply _).symm⟩

/-- Every complete raw fiber of the retained molecule's update is finite. -/
theorem canonicalGeometricUpdate_finite_fiber (query : ℝ≥0)
    (output : Definition51FullConfiguration d N) :
    {initial | canonicalGeometricUpdate M deleted bounds hd positive tau query initial = output}.Finite := by
  let chart := definition51FullConfigurationEquiv d N
  have finite := Section15StructuralEngine.Section5GeometricPieceOperators.finite_injectedFlow_fiber
    deleted Identity.equivFin hd positive tau query (canonicalPhysicalInputEmbedding M bounds) (chart output)
  apply (finite.image chart.symm).subset
  intro initial atOutput
  refine ⟨chart initial, ?_, chart.symm_apply_apply initial⟩
  apply chart.symm.injective
  exact atOutput.trans (chart.symm_apply_apply output).symm

variable {s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Complete own retained paper weight with its own O sign and the
explicit original full AL-prime product. -/
def retainedCanonicalSignedWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  overlapAtomSign (retainedCanonicalOneLayer split).molecule.data *
    paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split) *
    ∏ overlap ∈ definition510PenroseAllowedPrime
      (definition510Equation525PhysicalUnderlyingBase split.source.1) s_le_N
      parameters.Lambda split.two_le_Lambda split.source.2.1,
      possibleOverlapNoninteractionFactor (definition510Equation525PhysicalUnderlyingBase split.source.1)
        hd positive parameters.Lambda parameters.Gamma tau.1 overlap initial

/-- Nonzero complete retained weight supplies the actual retained BODY support. -/
theorem retainedCanonicalSignedWeight_ne_zero_body (initial : Definition51FullConfiguration d N)
    (active : retainedCanonicalSignedWeight hd positive tau split initial ≠ 0) :
    clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 := by
  exact paperWeight_ne_zero_clusterSupport _ _ hd positive _ _ _ initial (retainedCanonicalIndex split)
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp active).1).2

/-- Reuse the same retained raw-fiber comparison for signed and unsigned
weights supported on the retained molecule's actual BODY event. -/
theorem ae_sourceRetainedWeightedOperator_eq_canonical
    (firstWeight secondWeight : Definition51FullConfiguration d N → ℝ)
    (weights : firstWeight =ᵐ[volume] secondWeight)
    (bodySupport : ∀ initial, secondWeight initial ≠ 0 →
      clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
            (fun initial => firstWeight initial * density initial) output =
          phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
            (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
            (fun initial => secondWeight initial * density initial) output := by
  let first := sourceRetainedGeometricFlow hd positive tau split.source tau.1
  let second := canonicalGeometricUpdate (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
    (retainedCanonical_labelBounds split) hd positive tau tau.1
  let support := {initial | firstWeight initial ≠ 0}
  have good : ∀ᵐ initial ∂volume,
      (initial ∈ support ↔ initial ∈ support) ∧ (initial ∈ support → first initial = second initial) := by
    filter_upwards [weights, ae_retainedCanonicalGeometricUpdate_eq_sourceRetained hd positive tau split]
      with initial same compare
    refine ⟨Iff.rfl, ?_⟩
    intro active
    have secondActive : secondWeight initial ≠ 0 := same ▸ active
    exact (compare (bodySupport initial secondActive)
      tau.1 le_rfl).symm
  have firstNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (first '' bad) = 0 :=
    fold_null hd positive tau _ tau.1 _ bad null
  have secondNull (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
      volume (second '' bad) = 0 :=
    canonicalGeometricUpdate_null_image (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
      (retainedCanonical_labelBounds split) hd positive tau tau.1 bad null
  have firstFinite (output : Definition51FullConfiguration d N) :
      {initial | first initial = output ∧ initial ∈ support}.Finite :=
    ((sourceSplitGeometricFlow_finite_fibers hd positive tau split.source tau.1 output).1).subset
      (fun _ member => member.1)
  have weightBadNull := secondNull {initial | firstWeight initial ≠ secondWeight initial} (ae_iff.mp weights)
  filter_upwards [Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    first second support support good
    (fun bad null => firstNull _ (measure_mono_null Set.inter_subset_left null))
    (fun bad null => secondNull _ (measure_mono_null Set.inter_subset_left null)) firstFinite,
    measure_eq_zero_iff_ae_notMem.mp weightBadNull] with output raw avoids
  intro density
  have indicator : support.indicator (fun initial => firstWeight initial * density initial) =
      (fun initial => firstWeight initial * density initial) := by
    funext initial
    by_cases active : firstWeight initial ≠ 0
    · exact Set.indicator_of_mem active _
    · rw [Set.indicator_of_notMem active]
      rw [not_not.mp active, zero_mul]
  have compare := (raw.1 (fun initial => firstWeight initial * density initial)).2.2
  rw [indicator] at compare
  change phaseFiberSumReal first (fun initial => firstWeight initial * density initial) output =
    phaseFiberSumReal second (fun initial => secondWeight initial * density initial) output
  exact compare.trans (by
    apply tsum_congr
    intro initial
    have same : firstWeight initial.1 = secondWeight initial.1 := by
      by_contra different
      exact avoids ⟨initial.1, different, initial.2⟩
    exact congrArg (fun weight => weight * density initial.1) same)


/-- The retained operator uses its own genuine geometric update and its
own complete chronological paper weight, on one output set for all densities. -/
theorem ae_sourceRetainedOperator_eq_canonical :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        phaseFiberSumReal (sourceRetainedGeometricFlow hd positive tau split.source tau.1)
            (fun initial => sourceRetainedOrderedFactor hd positive tau split initial * density initial) output =
          phaseFiberSumReal (canonicalGeometricUpdate (retainedCanonicalOneLayer split)
            (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1)
            (fun initial => retainedCanonicalSignedWeight hd positive tau split initial * density initial) output := by
  exact ae_sourceRetainedWeightedOperator_eq_canonical hd positive tau split
    (sourceRetainedOrderedFactor hd positive tau split) (retainedCanonicalSignedWeight hd positive tau split)
    (ae_sourceRetainedOrderedFactor_eq_canonicalPaper split hd positive tau)
    (retainedCanonicalSignedWeight_ne_zero_body hd positive tau split)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
