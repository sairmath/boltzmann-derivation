module

public import Boltzmann.HardSphere.Section5ActualNativeRegularGraphAggregate
public import Boltzmann.HardSphere.Section5ActualRegularClassRootSymmetry

/-!
# Native regular class marginals at the original particle count

Only original retained classes with particle count equal to the ambient
sector are kept. The existing tail-placement equivalence and factorial
normalization preserve that count. Genuine input integrability supplies
all tail-section integrability; no output L1 assumption is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

private def nativeMarginal
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) : ℝ :=
  ∫ tail : Configuration d n,
    ∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      if definition537PhysicalRetainedParticleCount retained.1 = s + n then
        fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
          (actualTailAppend head tail) else 0

private theorem placement_count
    (cls : Definition511F parameters ell s)
    (subset : Definition537PhysicalRegularAdmissibleTailSubset n cls)
    (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
    definition537PhysicalRetainedParticleCount placement.1.1.1 = definition537Definition511FParticleCount cls :=
  (definition537_physicalRegularRetainedParticleCount_eq_definition511 placement.1.1).trans
    (congrArg definition537Definition511FParticleCount placement.1.2)

private theorem native_marginal_sum_eq_subset_sum
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) :
    (∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      if definition537PhysicalRetainedParticleCount retained.1 = s + n then
        ∫ tail : Configuration d n,
          fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
            (actualTailAppend head tail) else 0) =
      ∑' cls : Definition511F parameters ell s,
        if definition537Definition511FParticleCount cls = s + n then
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head else 0 := by
  rw [tsum_fullRegular_eq_tailSigma]
  apply tsum_congr
  intro cls
  by_cases counted : definition537Definition511FParticleCount cls = s + n
  · rw [ite_eq_left counted]
    apply tsum_congr
    intro subset
    unfold fullRegularSubsetTailIntegral
    apply tsum_congr
    intro placement
    by_cases full : retainedClassIsFull placement.1.1.1
    · rw [dite_eq_left full, placement_count cls subset placement, ite_eq_left counted]
      simp only [fullRegularPlacementTerm, dite_eq_left full]
    · simp only [dite_eq_right full, fullRegularPlacementTerm, integral_zero]
  · rw [ite_eq_right counted]
    have zero (subset : Definition537PhysicalRegularAdmissibleTailSubset n cls)
        (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
        (if full : retainedClassIsFull placement.1.1.1 then
          if definition537PhysicalRetainedParticleCount placement.1.1.1 = s + n then
            ∫ tail : Configuration d n,
              fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau
                ⟨placement.1.1.1, placement.1.1.2, full⟩ density (actualTailAppend head tail)
          else 0 else 0) = 0 := by
      by_cases full : retainedClassIsFull placement.1.1.1
      · rw [dite_eq_left full, placement_count cls subset placement, ite_eq_right counted]
      · exact dite_eq_right full
    simp_rw [zero, tsum_zero]

private theorem ae_nativeMarginal_symmetric
    (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ)
    (symmetric : ∀ (names : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (names label)) = density initial)
    (permutation : Equiv.Perm (Fin s)) :
    (fun head => nativeMarginal (ell := ell) (fits := fits) two hd positive tau density
      (relabelConfiguration permutation head)) =ᵐ[volume]
        nativeMarginal (ell := ell) (fits := fits) two hd positive tau density := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  let roots : Equiv.Perm (Definition510Root s) :=
    (definition46ParticleLabelEquivFin s).trans
      (permutation.trans (definition46ParticleLabelEquivFin s).symm)
  have original := ae_actualNativeRegularClass_sum_root_covariance (ell := ell) (s_le_N := fits)
    two hd positive tau ellPositive roots
  have sections := Measure.ae_ae_of_ae_prod
    (actualTailCoordinates_measurePreserving.quasiMeasurePreserving.ae original)
  have input : (fun initial => density (fun label => initial
      (actualRegularRootParticlePermutation fits roots label))) = density := funext (symmetric _)
  have appendRead (head : Configuration d s) (tail : Configuration d n) :
      (fun label => actualTailAppend head tail (actualRegularRootParticlePermutation fits roots label)) =
        actualTailAppend (relabelConfiguration permutation head) tail :=
    actualTailAppend_paperRootPermutation fits permutation head tail
  filter_upwards [sections] with head slice
  unfold nativeMarginal
  apply integral_congr_ae
  filter_upwards [slice] with tail read
  simpa only [actualTailCoordinates_apply, appendRead, input] using read density

private theorem ae_nativeMarginal_eq_normalized
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ (names : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (names label)) = density initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      definition48InverseFactorialReal n * nativeMarginal (ell := ell) (fits := fits) two hd positive tau density head =
        ∑' cls : Definition511F parameters ell s,
          if definition537Definition511FParticleCount cls = s + n then
            normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head else 0 := by
  letI := fullRegularRetainedClass_finite (N := s + n) (ell := ell) (s_le_N := fits) two
  letI := Fintype.ofFinite (FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511F parameters ell s)
  have slices := ae_all_iff.mpr fun retained : FullRegularRetainedClass
      (N := s + n) (ell := ell) (s := s) (parameters := parameters) =>
    (integrable_actualTailAppend _
      (integrable_fullRegularRetainedComplementTerm (s_le_N := fits)
        hd positive tau two retained density inputL1)).1
  have perClass (cls : Definition511F parameters ell s) :
      ∀ᵐ head : Configuration d s ∂volume,
        definition48InverseFactorialReal n *
          (if definition537Definition511FParticleCount cls = s + n then
            ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
              fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head else 0) =
          if definition537Definition511FParticleCount cls = s + n then
            normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head else 0 := by
    by_cases counted : definition537Definition511FParticleCount cls = s + n
    · have size : definition537Definition511FParticleCount cls - s ≤ n := by omega
      filter_upwards [ae_fullRegularSubset_factorial_normalized (s_le_N := fits)
        two hd positive tau cls size] with head normalized
      rw [ite_eq_left counted, ite_eq_left counted]
      simpa only [normalizedFullRegularSectorTerm, dite_eq_left size] using normalized density symmetric
    · exact Filter.Eventually.of_forall fun _ => by
        rw [ite_eq_right counted, ite_eq_right counted, mul_zero]
  filter_upwards [slices, ae_all_iff.mpr perClass] with head slice normalized
  have exchange : nativeMarginal (ell := ell) (fits := fits) two hd positive tau density head =
      ∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
        if definition537PhysicalRetainedParticleCount retained.1 = s + n then
          ∫ tail : Configuration d n,
            fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
              (actualTailAppend head tail) else 0 := by
    unfold nativeMarginal
    simp only [tsum_fintype]
    have every (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters)) :
        Integrable (fun tail : Configuration d n =>
          if definition537PhysicalRetainedParticleCount retained.1 = s + n then
            fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
              (actualTailAppend head tail) else 0) := by
      by_cases counted : definition537PhysicalRetainedParticleCount retained.1 = s + n
      · simpa only [ite_eq_left counted] using slice retained
      · simpa only [ite_eq_right counted] using
          (show Integrable (fun _ : Configuration d n => (0 : ℝ)) from integrable_zero _ _ _)
    rw [integral_finsetSum Finset.univ (fun retained _ => every retained)]
    apply Finset.sum_congr rfl
    intro retained _
    by_cases counted : definition537PhysicalRetainedParticleCount retained.1 = s + n
    · simp only [ite_eq_left counted]
    · simp only [ite_eq_right counted, integral_zero]
  rw [exchange, native_marginal_sum_eq_subset_sum two hd positive tau]
  simp only [tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cls _
  simpa only [tsum_fintype] using normalized cls

/-- The original normalized sector class sum restricted to its native
particle count is root-symmetric for a genuinely symmetric integrable input.
This is the k=0 sum that the actual tensor consumer uses; both original
factorials are retained in normalizedFullRegularSectorTerm. -/
theorem ae_actualNativeNormalizedRegularSum_symmetric
    (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ (names : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (names label)) = density initial)
    (permutation : Equiv.Perm (Fin s)) :
    (fun head => ∑' cls : Definition511F parameters ell s,
      if definition537Definition511FParticleCount cls = s + n then
        normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density
          (relabelConfiguration permutation head) else 0) =ᵐ[volume]
      (fun head => ∑' cls : Definition511F parameters ell s,
        if definition537Definition511FParticleCount cls = s + n then
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head else 0) := by
  have read := ae_nativeMarginal_eq_normalized (ell := ell) (fits := fits) two hd positive tau density inputL1 symmetric
  have moved := (measurePreserving_relabelConfiguration (d := d) permutation).quasiMeasurePreserving.ae read
  filter_upwards [read, moved,
    ae_nativeMarginal_symmetric (fits := fits) two hd positive tau ellPositive density symmetric permutation]
    with head same shifted invariant
  exact shifted.symm.trans ((congrArg (fun value => definition48InverseFactorialReal n * value) invariant).trans same)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
