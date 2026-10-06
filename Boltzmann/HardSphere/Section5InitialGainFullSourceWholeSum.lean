module

public import Boltzmann.HardSphere.Section5InitialGainFullSourceTarget
public import Boltzmann.HardSphere.Section5InitialGainFullSourceGeometricHistoryIntegral

/-!
# The actual corrected PAPER sum in its finite whole-class image

The gain-preserving source injection supplies each attained class with its
unique actual source. Its representative and Q integral are precisely the
decorated native whole already used in the history estimate. Reindexing
this finite image has coefficient one; no weight is defined outside it,
and no geometric isomorphism invariance or target coverage is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceWholeSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceGeometricHistoryIntegral
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private instance sourceFinite : Finite (FullSource parameters ell H) := by
  letI := sourceChoice_finite (normalizedSections parameters) ell.1 H
  infer_instance
private instance sourceFintype : Fintype (FullSource parameters ell H) := Fintype.ofFinite _

variable (terminalCap : H.card ≤ parameters.A ell.1)

private def sourceForImage (target : ↥(fullSourceTargetImage terminalCap)) :
    FullSource parameters ell H :=
  Classical.choose (Finset.mem_image.mp target.2)

private theorem sourceForImage_class (target : ↥(fullSourceTargetImage terminalCap)) :
    fullSourceToRootClass terminalCap (sourceForImage terminalCap target) = target.1 :=
  (Classical.choose_spec (Finset.mem_image.mp target.2)).2

private def sourceImageEquiv :
    FullSource parameters ell H ≃ ↥(fullSourceTargetImage terminalCap) where
  toFun source := ⟨fullSourceToRootClass terminalCap source,
    Finset.mem_image.mpr ⟨source, Finset.mem_univ _, rfl⟩⟩
  invFun := sourceForImage terminalCap
  left_inv _source := fullSourceToRootClass_injective terminalCap
    (sourceForImage_class terminalCap _)
  right_inv target := Subtype.ext (sourceForImage_class terminalCap target)

/-- The attained target is represented by its unique source's actual
decorated whole, with its original gain ends and literal terminal roots. -/
def fullSourceImageRepresentative (target : ↥(fullSourceTargetImage terminalCap)) :
    InitialGainExactFRootRepresentative (parameters.fParameters ell) H :=
  fullSourceTargetRepresentative terminalCap (sourceForImage terminalCap target)

/-- This representative belongs to the same gain-preserving class and is
full, exactly qualified, and rooted at the original H. -/
theorem fullSourceImageRepresentative_spec (target : ↥(fullSourceTargetImage terminalCap)) :
    Quotient.mk _ (fullSourceImageRepresentative terminalCap target) = target.1 ∧
      (fullSourceImageRepresentative terminalCap target).1.ExactIsFRepresentative
        (parameters.fParameters ell) ∧
      (fullSourceImageRepresentative terminalCap target).1.molecule.data.IsFull ∧
      (fullSourceImageRepresentative terminalCap target).1.molecule.labels.rootLabelSet
        (fullSourceImageRepresentative terminalCap target).1.molecule.data.layers = H :=
  ⟨sourceForImage_class terminalCap target,
    (fullSourceImageRepresentative terminalCap target).2⟩

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)

private def sourceWholeValue (source : FullSource parameters ell H)
    (root : LabelConfiguration d H) : ℝ≥0∞ :=
  fullSourceWholeGeometricMajorant source.1 source.2 hd positive tau fA
    (boundaries _ (forest (normalizedSections parameters) source.1)) root

/-- The genuine whole Q of the selected actual source representative.
The definition is restricted to the actual finite image; it has no
artificial extension on unattained classes. -/
def fullSourceImageWholeGeometricMajorant (target : ↥(fullSourceTargetImage terminalCap))
    (root : LabelConfiguration d H) : ℝ≥0∞ :=
  sourceWholeValue hd positive tau fA boundaries (sourceForImage terminalCap target) root

private theorem whole_sum_reindex (root : LabelConfiguration d H) :
    (∑ source : FullSource parameters ell H, sourceWholeValue hd positive tau fA boundaries source root) =
      ∑ target : ↥(fullSourceTargetImage terminalCap),
        fullSourceImageWholeGeometricMajorant terminalCap hd positive tau fA boundaries target root := by
  symm
  exact (sourceImageEquiv terminalCap).symm.sum_comp
    (fun source => sourceWholeValue hd positive tau fA boundaries source root)

variable (positiveH : ∀ label ∈ H, 1 ≤ label)
  (small : epsilon ≤ 1)
  (capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1, 1 ≤ parameters.Lambda piece.1)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (initialL1 : Integrable (fA 0))
  (factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 → Integrable (fA ((n : ℝ≥0) * tau.1)))

include small capPositive f0 finite initialL1 factorL1 in
/-- The original corrected PAPER sum is bounded by the actual whole Q
sum on its finite gain-preserving image, once per class. All input L1,
root coordinates, epsilon factors and original boundaries are retained. -/
theorem ae_fullSourcePaperSum_le_imageWholeSum :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      ENNReal.ofReal (fullSourcePaperSum parameters ell hd positive tau fA boundaries H positiveH root) ≤
        ∑ target : ↥(fullSourceTargetImage terminalCap),
          fullSourceImageWholeGeometricMajorant terminalCap hd positive tau fA boundaries target root := by
  have each := ae_all_iff.mpr (fun source : FullSource parameters ell H =>
    ae_fullSourcePaperHistory_whole_majorant source.1 source.2 positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1))
      small capPositive f0 finite initialL1 factorL1)
  filter_upwards [each] with root good
  change ENNReal.ofReal (∑ source : FullSource parameters ell H,
    fullSourcePaperValue source positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1)) root) ≤ _
  rw [ENNReal.ofReal_sum_of_nonneg (fun source _ =>
    fullSourcePaperValue_nonnegative source positiveH hd positive tau fA
      (boundaries _ (forest (normalizedSections parameters) source.1)) root)]
  apply le_trans (Finset.sum_le_sum (fun source _ => (good source).2))
  exact (whole_sum_reindex terminalCap hd positive tau fA boundaries root).le

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceWholeSum

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceWholeSum
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceGeometricHistoryIntegral
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Reindex only the nonnegative integral values over the genuine finite
source image. No measurability of the whole-Q root functions is needed. -/
theorem fullSourceWholeIntegral_sum_eq_image_sum
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (terminalCap : H.card ≤ parameters.A ell.1)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
      forest.Edge → InitialLinkBoundaryConvention) :
    (∑ source : FullSource parameters ell H,
      ∫⁻ root : LabelConfiguration d H,
        fullSourceWholeGeometricMajorant source.1 source.2 hd positive tau fA
          (boundaries _ (forest (normalizedSections parameters) source.1)) root) =
      ∑ target : ↥(fullSourceTargetImage terminalCap),
        ∫⁻ root : LabelConfiguration d H,
          fullSourceImageWholeGeometricMajorant terminalCap hd positive tau fA boundaries target root := by
  symm
  exact (sourceImageEquiv terminalCap).symm.sum_comp
    (fun source => ∫⁻ root : LabelConfiguration d H,
      sourceWholeValue hd positive tau fA boundaries source root)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceWholeSum
