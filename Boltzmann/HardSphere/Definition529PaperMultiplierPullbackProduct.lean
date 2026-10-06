module

public import Boltzmann.HardSphere.ExactPenroseEquation510PaperIndicatorBridge
public import Boltzmann.HardSphere.Definition529ActualComponentClusterProduct
public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairProduct
public import Boltzmann.HardSphere.Definition529PaperOrderPullbackProduct

/-!
# Complete literal paper-factor product for given actual overlap times

The existing realization-relative three-factor equation-(5.10) product
splits over the actual Definition-5.14 components. Each local factor is the
SAME existing product API evaluated at the genuine component carrier boundary
and the constructed pullback of the GIVEN original physical overlap times.
Cluster and joined-pair factors retain the original truncated dynamics and
the original physical initial configuration.

No new multiplier is defined. Empty O-atom carriers and an empty residual
use the existing order predicate and finite-product conventions; the
separate Definition-5.3 C-molecule indicator is unchanged and is not
identified with a different definition here. The total choice-based paper
indicator is also unchanged: independently selected local times are not
substituted for these actual pullbacks.

This does not prove time-choice independence, identify certified `Unit`
order with paper order, replace projected trajectories by independent local
trajectories, or prove the physical operator identities (5.14)/(5.59).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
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
    (Hprev : Finset ℕ)
    (z0 : Definition51FullConfiguration d N)
    (times : Definition57ExactPaperOverlapTimeRealization realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing)

/-- The complete existing paper product at one GIVEN genuine original time
realization is the product of the same existing API on its actual component
pullbacks. No extra support, clock, forest, or factorization premise occurs. -/
theorem retainedPaperIndicatorProductAtRealization_eq_prod_actualComponentPullbacks :
    definition57ExactPaperIndicatorProductAtRealization realization.truncated
        realization.retained realization.equation510Boundary times =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57ExactPaperIndicatorProductAtRealization realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part)
          (realization.retainedActualComponentPaperOverlapTimeRealization
            Hprev part z0 times) := by
  simp only [definition57ExactPaperIndicatorProductAtRealization]
  rw [realization.retainedActualComponentClusterIndicator_product Hprev z0,
    realization.retainedActualComponentJoinedPairIndicator_product Hprev z0,
    realization.retainedPaperOverlapOrderIndicator_eq_prod_actualComponentPullbacks
      Hprev z0 times]
  simp only [Finset.prod_mul_distrib]

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
