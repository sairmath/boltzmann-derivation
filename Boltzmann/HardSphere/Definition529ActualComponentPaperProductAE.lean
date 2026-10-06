module

public import Boltzmann.HardSphere.PaperOverlapTimeChoiceAE
public import Boltzmann.HardSphere.Definition529TotalPaperProductNonzeroRelativeVelocity

/-!
# Almost-everywhere actual-component paper-time and product identities

The original physical-initial exceptional set is obtained from the FIXED
retained molecule, its actual reconstruction boundary and its exact O-atom
indexing. It precedes not only every reference realization, but also EVERY
root-splitting parameter. No intersection over root splittings is needed:
the existing conditional component theorems depend only on the same
original reference's velocity inequalities.

Thus every genuine local paper-time choice equals the literal original
pullback, and the existing TOTAL PAPER multiplier factors into the existing
TOTAL PAPER multipliers of the actual components whenever an original
reference is supplied AFTER the AE quantifier. The reference-existence
condition in the second conclusion is explicit; off-support totalization
is a separate theorem, not silently assumed.

These statements retain the actual truncated dynamics, physical labels and
original initial configurations. They do not identify PAPER and CERTIFIED
order or prove independent-component configuration locality or (5.59).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)

include hdimension hepsilon

/-- A single original physical AE set forces every actual local time
function to be the genuine original pullback, for ALL root splittings
and all reference/local choices introduced only AFTER AE. -/
theorem ae_retainedActualComponentPaperOverlapTime_function_eq_pullback :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ (Hprev : Finset ℕ)
        (reference : Definition57ExactPaperOverlapTimeRealization realization.truncated
          realization.retained realization.equation510Boundary z0
          realization.retainedPaperOAtomIndexing)
        (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
        (requested : Definition57ExactPaperOverlapTimeRealization realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part) z0
          (realization.retainedActualComponentPaperOAtomIndexing Hprev part)),
        requested.overlapTime =
          (realization.retainedActualComponentPaperOverlapTimeRealization
            Hprev part z0 reference).overlapTime := by
  have good := ae_definition57ExactPaperOverlapTimeRealization_virtualVelocities_ne
    realization.truncated realization.retained realization.equation510Boundary
    realization.retainedPaperOAtomIndexing (by omega) hepsilon
  filter_upwards [good] with z0 allReferences
  intro Hprev reference part requested
  exact realization.retainedActualComponentPaperOverlapTime_function_eq_of_originalNonzeroRelativeVelocity
    Hprev z0 hdimension hepsilon reference (allReferences reference) part requested

/-- The total ORIGINAL PAPER product factors into the total ACTUAL
component PAPER products at almost every original physical initial point,
on original realization support. All splitting/reference choices follow AE. -/
theorem ae_retainedTotalPaperIndicatorProduct_eq_prod_actualComponents_of_nonempty :
    ∀ᵐ z0 : Definition51FullConfiguration d N ∂volume,
      ∀ Hprev : Finset ℕ,
        Nonempty (Definition57ExactPaperOverlapTimeRealization realization.truncated
          realization.retained realization.equation510Boundary z0
          realization.retainedPaperOAtomIndexing) →
        definition57ExactTotalPaperIndicatorProduct realization.truncated
            realization.retained realization.equation510Boundary z0
            realization.retainedPaperOAtomIndexing =
          ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
            definition57ExactTotalPaperIndicatorProduct realization.truncated
              (definition514ActualComponentOneLayerMolecule
                realization.retainedExactFAtRoot Hprev part)
              (realization.retainedActualComponentCarrierBoundary Hprev part) z0
              (realization.retainedActualComponentPaperOAtomIndexing Hprev part) := by
  have good := ae_definition57ExactPaperOverlapTimeRealization_virtualVelocities_ne
    realization.truncated realization.retained realization.equation510Boundary
    realization.retainedPaperOAtomIndexing (by omega) hepsilon
  filter_upwards [good] with z0 allReferences
  rintro Hprev ⟨reference⟩
  exact realization.retainedTotalPaperIndicatorProduct_eq_prod_actualComponents_of_nonzeroRelativeVelocity
    Hprev z0 hdimension hepsilon reference (allReferences reference)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
