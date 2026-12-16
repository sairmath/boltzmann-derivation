module

public import Boltzmann.HardSphere.Section5ActualRegularAggregateRootCovariance
public import Boltzmann.HardSphere.Section5ActualRegularClassCorrelation
public import Boltzmann.HardSphere.Section5ActualSectorAESymmetry

/-!
# Root symmetry of the original complete regular correlation class sum

Slice the actual regular aggregate covariance through the original append
chart. Input L1 supplies every retained output and tail-section L1 law.
The unchanged finite subset sums and factorial normalization then give
sector symmetry. The actual previous density, original class/particle
series interchange and whole nonroot correlation orbit supply the final
class-sum identity, including the zero absent and nonfull branches.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators

noncomputable section

private def paperRootPermutation {s : ℕ} (permutation : Equiv.Perm (Fin s)) :
    Equiv.Perm (Definition510Root s) :=
  (definition46ParticleLabelEquivFin s).trans
    (permutation.trans (definition46ParticleLabelEquivFin s).symm)

private theorem paperRootPermutation_apply {s : ℕ} (permutation : Equiv.Perm (Fin s))
    (particle : Fin s) :
    paperRootPermutation permutation ((definition46ParticleLabelEquivFin s).symm particle) =
      (definition46ParticleLabelEquivFin s).symm (permutation particle) := by
  simp only [paperRootPermutation, Equiv.trans_apply, Equiv.apply_symm_apply]

private theorem ambient_root_label {s n : ℕ} (fits : s ≤ s + n)
    (permutation : Equiv.Perm (Fin s)) (particle : Fin s) :
    actualRegularRootParticlePermutation fits (paperRootPermutation permutation)
        ((definition46ParticleLabelEquivFin (s + n)).symm (Fin.castAdd n particle)) =
      (definition46ParticleLabelEquivFin (s + n)).symm (Fin.castAdd n (permutation particle)) := by
  have rootRead := actualRegularRootParticlePermutation_root fits (paperRootPermutation permutation)
    ((definition46ParticleLabelEquivFin s).symm particle)
  rw [paperRootPermutation_apply] at rootRead
  exact Subtype.ext rootRead

private theorem ambient_tail_label {s n : ℕ} (fits : s ≤ s + n)
    (permutation : Equiv.Perm (Fin s)) (particle : Fin n) :
    actualRegularRootParticlePermutation fits (paperRootPermutation permutation)
        ((definition46ParticleLabelEquivFin (s + n)).symm (Fin.natAdd s particle)) =
      (definition46ParticleLabelEquivFin (s + n)).symm (Fin.natAdd s particle) := by
  apply actualRegularRootParticlePermutation_nonroot
  change ¬ s + particle.1 + 1 ∈ Finset.Icc 1 s
  simp only [Finset.mem_Icc]
  omega

private theorem actualTailAppend_read {d s n : ℕ} (head : Configuration d s)
    (tail : Configuration d n) (particle : Fin (s + n)) :
    actualTailAppend head tail ((definition46ParticleLabelEquivFin (s + n)).symm particle) =
      appendConfiguration head tail particle :=
  congrFun ((definition51FullConfigurationEquiv d (s + n)).apply_symm_apply
    (appendConfiguration head tail)) particle

private theorem actualTailAppend_rootPermutation {d s n : ℕ} (fits : s ≤ s + n)
    (permutation : Equiv.Perm (Fin s)) (head : Configuration d s) (tail : Configuration d n) :
    (fun label => actualTailAppend head tail
      (actualRegularRootParticlePermutation fits (paperRootPermutation permutation) label)) =
      actualTailAppend (relabelConfiguration permutation head) tail := by
  apply (definition51FullConfigurationEquiv d (s + n)).injective
  funext particle
  change actualTailAppend head tail
      (actualRegularRootParticlePermutation fits (paperRootPermutation permutation)
        ((definition46ParticleLabelEquivFin (s + n)).symm particle)) =
    actualTailAppend (relabelConfiguration permutation head) tail
      ((definition46ParticleLabelEquivFin (s + n)).symm particle)
  refine Fin.addCases (fun root => ?_) (fun other => ?_) particle
  · rw [ambient_root_label, actualTailAppend_read, actualTailAppend_read,
      appendConfiguration_castAdd, appendConfiguration_castAdd]
    rfl
  · rw [ambient_tail_label, actualTailAppend_read, actualTailAppend_read,
      appendConfiguration_natAdd, appendConfiguration_natAdd]

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

private def regularMarginal
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) : ℝ :=
  ∫ tail : Configuration d n,
    ∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
        (actualTailAppend head tail)

private theorem ae_regularMarginal_symmetric (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ)
    (symmetric : ∀ (names : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (names label)) = density initial)
    (permutation : Equiv.Perm (Fin s)) :
    (fun head => regularMarginal (ell := ell) (fits := fits) two hd positive tau density
      (relabelConfiguration permutation head)) =ᵐ[volume]
        regularMarginal (ell := ell) (fits := fits) two hd positive tau density := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  have original := ae_fullRegularRetained_sum_root_covariance (ell := ell) (s_le_N := fits)
    two hd positive tau ellPositive (paperRootPermutation permutation)
  have sections := Measure.ae_ae_of_ae_prod
    (actualTailCoordinates_measurePreserving.quasiMeasurePreserving.ae original)
  have input : (fun initial => density (fun label => initial
      (actualRegularRootParticlePermutation fits (paperRootPermutation permutation) label))) = density :=
    funext (symmetric _)
  filter_upwards [sections] with head slice
  unfold regularMarginal
  apply integral_congr_ae
  filter_upwards [slice] with tail read
  simpa only [actualTailCoordinates_apply, actualTailAppend_rootPermutation, input] using read density

private theorem ae_regularMarginal_eq_normalized
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ (names : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (names label)) = density initial) :
    ∀ᵐ head : Configuration d s ∂volume,
      definition48InverseFactorialReal n * regularMarginal (ell := ell) (fits := fits) two hd positive tau density head =
        ∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head := by
  letI := fullRegularRetainedClass_finite (N := s + n) (ell := ell) (s_le_N := fits) two
  letI := Fintype.ofFinite (FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
  have slices := ae_all_iff.mpr fun retained : FullRegularRetainedClass
      (N := s + n) (ell := ell) (s := s) (parameters := parameters) =>
    (integrable_actualTailAppend _
      (integrable_fullRegularRetainedComplementTerm (s_le_N := fits)
        hd positive tau two retained density inputL1)).1
  filter_upwards [slices, ae_fullRegularSector_factorial_normalized (ell := ell) (fits := fits) two hd positive tau]
    with head slice normalized
  have exchange : regularMarginal (ell := ell) (fits := fits) two hd positive tau density head =
      ∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters),
        ∫ tail : Configuration d n,
          fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
            (actualTailAppend head tail) := by
    unfold regularMarginal
    simp only [tsum_fintype]
    exact integral_finsetSum Finset.univ (fun retained _ => slice retained)
  rw [exchange, fullRegular_marginalSum_eq_subsetSum]
  exact normalized density symmetric

private theorem ae_normalizedRegularSum_symmetric_pointwise (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ (names : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (names label)) = density initial)
    (permutation : Equiv.Perm (Fin s)) :
    (fun head => ∑' cls : Definition511F parameters ell s,
      normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density
        (relabelConfiguration permutation head)) =ᵐ[volume]
      (fun head => ∑' cls : Definition511F parameters ell s,
        normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) := by
  have read := ae_regularMarginal_eq_normalized (ell := ell) (fits := fits) two hd positive tau density inputL1 symmetric
  have shifted := (measurePreserving_relabelConfiguration (d := d) permutation).quasiMeasurePreserving.ae read
  filter_upwards [read, shifted,
    ae_regularMarginal_symmetric (fits := fits) two hd positive tau ellPositive density symmetric permutation]
    with head same moved invariant
  exact moved.symm.trans ((congrArg (fun value => definition48InverseFactorialReal n * value) invariant).trans same)

private theorem ae_normalizedRegularSum_symmetric (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ names : Equiv.Perm (Definition46ParticleLabel (s + n)),
      (fun initial => density (fun label => initial (names label))) =ᵐ[volume] density)
    (permutation : Equiv.Perm (Fin s)) :
    (fun head => ∑' cls : Definition511F parameters ell s,
      normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density
        (relabelConfiguration permutation head)) =ᵐ[volume]
      (fun head => ∑' cls : Definition511F parameters ell s,
        normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  let representative := symmetricDensityRepresentative density
  have same : representative =ᵐ[volume] density := symmetricDensityRepresentative_ae_eq density symmetric
  have read := ae_all_iff.mpr fun cls : Definition511F parameters ell s =>
    ae_normalizedFullRegularSectorTerm_congr (fits := fits) two hd positive tau representative density same cls
  have shifted := (measurePreserving_relabelConfiguration (d := d) permutation).quasiMeasurePreserving.ae read
  filter_upwards [read, shifted,
    ae_normalizedRegularSum_symmetric_pointwise (fits := fits) two hd positive tau ellPositive
      representative (inputL1.congr same.symm) (symmetricDensityRepresentative_symmetric density) permutation]
    with head values moved invariant
  exact (tsum_congr moved).symm.trans (invariant.trans (tsum_congr values))

variable (caps : ℕ → ℕ) (L : ℕ)
  (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

include capPositive finite in
private theorem ae_original_regular_series_readback :
    ∀ᵐ head : Configuration d s ∂volume,
      epsilon ^ (s * (d - 1)) *
        (∑' n, ∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
            (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
        ∑' cls : Definition511F parameters ell s,
          actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511F parameters ell s)
  have each := ae_all_iff.mpr fun cls : Definition511F parameters ell s =>
    ae_actualRegularClassSeries_eq_correlation two hd positive tau caps L capPositive f0 finite cls
  filter_upwards [ae_actualPreviousRegularSeries_tsum_comm two hd positive tau caps L capPositive f0 finite,
    each] with head swapped read
  rw [swapped]
  simp only [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun cls _ => read cls)

include capPositive finite in
/-- The full original regular correlation class sum is AE symmetric in
its fixed [s] roots. Every original particle sector, tail integral,
factorial and nonroot permutation remains in the proved readback.
All analytic inputs come from the actual previous layer and initial law. -/
theorem ae_actualRegularCorrelationClassSum_symmetric (ellPositive : 1 ≤ ell)
    (permutation : Equiv.Perm (Fin s)) :
    (fun head => ∑' cls : Definition511F parameters ell s,
      actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls
        (relabelConfiguration permutation head)) =ᵐ[volume]
      (fun head => ∑' cls : Definition511F parameters ell s,
        actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head) := by
  have read := ae_original_regular_series_readback two hd positive tau caps L capPositive f0 finite
    (ell := ell) (s := s)
  have shifted := (measurePreserving_relabelConfiguration (d := d) permutation).quasiMeasurePreserving.ae read
  have each := ae_all_iff.mpr fun n : ℕ =>
    ae_normalizedRegularSum_symmetric (fits := Nat.le_add_right s n) two hd positive tau ellPositive
      (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n))
      (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0 (s + n))
      (ae_actualPreviousLayerDensity_symmetric hd positive caps parameters.Gamma tau.1 L f0) permutation
  filter_upwards [read, shifted, each] with head original moved sectors
  exact moved.symm.trans ((congrArg (fun value => epsilon ^ (s * (d - 1)) * value)
    (tsum_congr sectors)).trans original)

end

end Boltzmann.HardSphere.Section5ActualAE.Topological

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Boltzmann.Statistical

/-- The original root permutation acts only on the head of the physical append chart. -/
theorem actualTailAppend_paperRootPermutation {d s n : ℕ} (fits : s ≤ s + n)
    (permutation : Equiv.Perm (Fin s)) (head : Configuration d s) (tail : Configuration d n) :
    (fun label => actualTailAppend head tail
      (actualRegularRootParticlePermutation fits
        ((definition46ParticleLabelEquivFin s).trans
          (permutation.trans (definition46ParticleLabelEquivFin s).symm)) label)) =
      actualTailAppend (relabelConfiguration permutation head) tail :=
  actualTailAppend_rootPermutation fits permutation head tail

end Boltzmann.HardSphere.Section5ActualAE.Topological
