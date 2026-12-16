module

public import Boltzmann.HardSphere.TotalPaperIndicatorInitialConfigurationLocalityAE

/-!
# Actual particle-coordinate representatives of the total PAPER multiplier

For any fixed complementary configuration, evaluate the existing total
PAPER multiplier at the genuine merge of the selected and complementary
physical coordinates. Its lift through restriction is pointwise local by
construction, on the ORIGINAL ambient particle subset with its actual
one-based labels.

The existing source-AE locality theorem identifies the original multiplier
with these lifts on ONE AE set of original full configurations, BEFORE
quantifying over EVERY frozen complementary configuration. This directly
specializes its arbitrary-target conclusion; it does not pull an AE set
back through a possibly singular section. The zero-complement choice is a
corollary, not a change of physical particle carriers or phase normalization.

No measurability of these representatives, pointwise equality between
arbitrary frozen-complement representatives at every local configuration,
or certified/PAPER multiplier identification is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

variable {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (indexing : Definition57ExactPaperOAtomIndexing M)

/-- An actual selected-coordinate representative, evaluated using the
existing physical split/merge equivalence and an arbitrary frozen complement. -/
def definition57ExactTotalPaperIndicatorOnParticleCoordinates
    (frozenComplement : Definition51ComplementConfiguration d boundary.ambient.particleSet) :
    Definition51PartialConfiguration d boundary.ambient.particleSet → ℝ :=
  fun localConfiguration => definition57ExactTotalPaperIndicatorProduct
    truncated M boundary
    (definition51MergeConfiguration boundary.ambient.particleSet
      localConfiguration frozenComplement) indexing

/-- The restriction lift of any fixed representative is pointwise local
on the exact original particle subset, merely by equality of its input. -/
theorem definition57ExactTotalPaperIndicatorOnParticleCoordinates_lift_dependsOnly
    (frozenComplement : Definition51ComplementConfiguration d boundary.ambient.particleSet) :
    Definition51FunctionDependsOnlyOn boundary.ambient.particleSet
      (fun source => definition57ExactTotalPaperIndicatorOnParticleCoordinates
        truncated M boundary indexing frozenComplement
        (definition51RestrictConfiguration boundary.ambient.particleSet source)) := by
  intro first second hrestriction
  exact congrArg
    (definition57ExactTotalPaperIndicatorOnParticleCoordinates
      truncated M boundary indexing frozenComplement) hrestriction

/-- One AE set of ORIGINAL full sources works for EVERY frozen complement.
The target is the literal merge, whose selected restriction agrees exactly;
no AE statement is pulled back along that merge section. -/
theorem ae_definition57ExactTotalPaperIndicatorProduct_eq_particleCoordinates
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      ∀ frozenComplement : Definition51ComplementConfiguration d boundary.ambient.particleSet,
        definition57ExactTotalPaperIndicatorProduct truncated M boundary source indexing =
          definition57ExactTotalPaperIndicatorOnParticleCoordinates
            truncated M boundary indexing frozenComplement
            (definition51RestrictConfiguration boundary.ambient.particleSet source) := by
  have good := ae_definition57ExactTotalPaperIndicatorProduct_eq_of_initialRestriction
    truncated M boundary indexing hdimension hepsilon
  filter_upwards [good] with source sourceLocal
  intro frozenComplement
  apply sourceLocal
    (definition51MergeConfiguration boundary.ambient.particleSet
      (definition51RestrictConfiguration boundary.ambient.particleSet source) frozenComplement)
  funext label
  exact (definition51MergeConfiguration_apply_mem boundary.ambient.particleSet
    (definition51RestrictConfiguration boundary.ambient.particleSet source)
    frozenComplement label.1 label.2).symm

/-- The zero frozen complement gives one definite particle-coordinate
representative of the ORIGINAL total PAPER multiplier almost everywhere. -/
theorem ae_definition57ExactTotalPaperIndicatorProduct_eq_zeroComplementCoordinates
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      definition57ExactTotalPaperIndicatorProduct truncated M boundary source indexing =
        definition57ExactTotalPaperIndicatorOnParticleCoordinates
          truncated M boundary indexing 0
          (definition51RestrictConfiguration boundary.ambient.particleSet source) := by
  filter_upwards
    [ae_definition57ExactTotalPaperIndicatorProduct_eq_particleCoordinates
      truncated M boundary indexing hdimension hepsilon] with source sourceLocal
  exact sourceLocal 0

/-- All complementary choices agree at restrictions of the SAME AE set of
original full sources. This is not a pointwise claim for every local input. -/
theorem ae_definition57ExactTotalPaperIndicatorOnParticleCoordinates_eq_all_complements
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      ∀ firstComplement secondComplement :
          Definition51ComplementConfiguration d boundary.ambient.particleSet,
        definition57ExactTotalPaperIndicatorOnParticleCoordinates
            truncated M boundary indexing firstComplement
            (definition51RestrictConfiguration boundary.ambient.particleSet source) =
          definition57ExactTotalPaperIndicatorOnParticleCoordinates
            truncated M boundary indexing secondComplement
            (definition51RestrictConfiguration boundary.ambient.particleSet source) := by
  filter_upwards
    [ae_definition57ExactTotalPaperIndicatorProduct_eq_particleCoordinates
      truncated M boundary indexing hdimension hepsilon] with source sourceLocal
  intro firstComplement secondComplement
  exact (sourceLocal firstComplement).symm.trans (sourceLocal secondComplement)

end

end Boltzmann.HardSphere
