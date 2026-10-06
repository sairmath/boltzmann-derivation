module

public import Boltzmann.HardSphere.TotalPaperIndicatorParticleCoordinates
public import Boltzmann.HardSphere.Definition529TotalPaperProductAE

/-!
# Actual-component particle-coordinate factors for the total PAPER multiplier

For each root splitting and each actual component, the proved original-
volume AE locality gives its actual particle-coordinate representative,
simultaneously for every frozen complement. The root-splitting parameters
form the COUNTABLE type Finset Nat and each actual component carrier is
finite. Thus one original physical AE set covers all these cases. No
intersection over arbitrary molecule presentations is used.

Combining this set with the already proved total PAPER product identity
gives a product of genuine component-coordinate functions, with every
complement family chosen only AFTER the AE quantifier. Actual physical
particle subsets and their one-based labels remain those of the existing
component carrier boundaries, whose exact component-support identity is
already proved. No measurable representative, integral change of variables,
null-set transport through a flow fiber, or certified/PAPER identification
is inferred from this multiplier identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- Countably many root splittings and finitely many actual components
share one ORIGINAL physical AE set, before all frozen complements. -/
theorem ae_retainedActualComponentTotalPaperIndicatorProduct_eq_particleCoordinates
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      ∀ (Hprev : Finset ℕ)
        (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
        (frozenComplement : Definition51ComplementConfiguration d
          (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet),
        definition57ExactTotalPaperIndicatorProduct realization.truncated
            (definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev part)
            (realization.retainedActualComponentCarrierBoundary Hprev part) source
            (realization.retainedActualComponentPaperOAtomIndexing Hprev part) =
          definition57ExactTotalPaperIndicatorOnParticleCoordinates realization.truncated
            (definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev part)
            (realization.retainedActualComponentCarrierBoundary Hprev part)
            (realization.retainedActualComponentPaperOAtomIndexing Hprev part)
            frozenComplement
            (definition51RestrictConfiguration
              (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet
              source) := by
  exact ae_all_iff.mpr fun Hprev => ae_all_iff.mpr fun part =>
    ae_definition57ExactTotalPaperIndicatorProduct_eq_particleCoordinates
      realization.truncated
      (definition514ActualComponentOneLayerMolecule realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part)
      (realization.retainedActualComponentPaperOAtomIndexing Hprev part)
      hdimension hepsilon

/-- The EXISTING total original PAPER multiplier equals the product of
actual component-coordinate functions on ONE original physical AE set.
Every splitting and complete complement family is quantified AFTER AE. -/
theorem ae_retainedTotalPaperIndicatorProduct_eq_prod_actualParticleCoordinates
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon) :
    ∀ᵐ source : Definition51FullConfiguration d N ∂volume,
      ∀ (Hprev : Finset ℕ)
        (complements : (part : Option
            (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) →
          Definition51ComplementConfiguration d
            (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet),
        definition57ExactTotalPaperIndicatorProduct realization.truncated
            realization.retained realization.equation510Boundary source
            realization.retainedPaperOAtomIndexing =
          ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
            definition57ExactTotalPaperIndicatorOnParticleCoordinates realization.truncated
              (definition514ActualComponentOneLayerMolecule
                realization.retainedExactFAtRoot Hprev part)
              (realization.retainedActualComponentCarrierBoundary Hprev part)
              (realization.retainedActualComponentPaperOAtomIndexing Hprev part)
              (complements part)
              (definition51RestrictConfiguration
                (realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet
                source) := by
  filter_upwards
    [realization.ae_retainedTotalPaperIndicatorProduct_eq_prod_actualComponents
      hdimension hepsilon,
    realization.ae_retainedActualComponentTotalPaperIndicatorProduct_eq_particleCoordinates
      hdimension hepsilon] with source productIdentity coordinates
  intro Hprev complements
  rw [productIdentity Hprev]
  apply Finset.prod_congr rfl
  intro part _hpart
  exact coordinates Hprev part (complements part)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
