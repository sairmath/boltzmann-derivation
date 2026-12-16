module

public import Boltzmann.HardSphere.Definition529ActualComponentClusterProduct
public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairProduct
public import Boltzmann.HardSphere.Definition529CertifiedOrderProjectedSupport

/-!
# The complete retained multiplier with projected component order support

The original certified-boundary truncated multiplier is exactly the product
of actual component cluster factors, actual component joined-pair factors,
and labeled associated support of the literal projected full-retained-set
trajectory.  All factors retain the original supplied truncated dynamics
and the original physical initial configuration.

The projected order factor is deliberately not identified with the certified
order factor of an independently evolved component subset.  Consequently
the component multiplier below is not asserted to be a local certified
truncated multiplier, to depend only on local initial coordinates, or to
complete the physical operator identities (5.14)/(5.59).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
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
    (Hprev : Finset ℕ)

/-- The actual component cluster and joined-pair factors, multiplied by
support on the literal projection of the ORIGINAL retained trajectory.
This definition does not replace that projection by an independent flow. -/
def retainedActualComponentProjectedOrderMultiplier
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  (∏ cluster : Definition57ExactCluster (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part).molecule,
    definition53TruncatedMoleculeIndicator realization.truncated
      ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        cluster) z0) *
  (∏ pair : Definition57ExactJoinedClusterEdgePair
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part),
    definition57ExactJoinedPairInteractionIndicator realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair) *
  definition57PropositionIndicator
    (realization.retainedCertifiedOrderProjectedComponentSupport Hprev part z0)

/-- Exact decomposition of the ENTIRE original certified truncated
multiplier.  The order factors use projections of one and the same original
retained trajectory, including the residual slot when it is empty.
No independent component-flow compatibility is assumed or concluded. -/
theorem retainedTruncatedIndicator_eq_prod_actualComponentProjectedOrderMultipliers
    (z0 : Definition51FullConfiguration d N) :
    realization.truncatedIndicator z0 =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        realization.retainedActualComponentProjectedOrderMultiplier Hprev part z0 := by
  change definition57ExactTruncatedMoleculeIndicator realization.truncated
    realization.retained realization.equation510Boundary z0 = _
  rw [definition57Equation510AtCertifiedBoundary,
    realization.retainedActualComponentClusterIndicator_product Hprev z0,
    realization.retainedActualComponentJoinedPairIndicator_product Hprev z0,
    realization.retainedCertifiedOrderIndicator_eq_prod_projectedComponentSupports Hprev z0]
  simp only [retainedActualComponentProjectedOrderMultiplier, Finset.prod_mul_distrib]

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
