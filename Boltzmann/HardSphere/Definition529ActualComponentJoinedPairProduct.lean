module

public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairEvent
public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairPartition

/-!
# The complete actual component joined-pair interaction product

The actual component joined-pair carriers partition the original carrier
exactly, without duplicate O-atom witnesses. Pointwise interaction-factor
equality was proved separately using the full reconstruction and edge
presentation comparisons, with both genuine contexts constructed.

Combining those two results proves the whole joined-pair factor of (5.10)
for the actual residual and single-root components at the SAME supplied
truncated dynamics and original initial configuration. No termwise fact is
inferred from an aggregate identity.

The certified individual-O-atom order factor, its literal paper-time
identification, independent local prescribed flows, and the physical
operator identities (5.14)/(5.59) remain separate obligations.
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

/-- The entire original joined-pair interaction product equals the
product over ACTUAL component joined-pair factors. Every index and every
factor is matched exactly before multiplication. -/
theorem retainedActualComponentJoinedPairIndicator_product
    (z0 : Definition51FullConfiguration d N) :
    (∏ pair : Definition57ExactJoinedClusterEdgePair realization.retained,
      definition57ExactJoinedPairInteractionIndicator realization.truncated realization.retained
        realization.equation510Boundary z0 pair) =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        ∏ pair : Definition57ExactJoinedClusterEdgePair
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part),
          definition57ExactJoinedPairInteractionIndicator realization.truncated
            (definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev part)
            (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair := by
  refine (realization.retainedActualComponentJoinedPairFamily_product Hprev
    (definition57ExactJoinedPairInteractionIndicator realization.truncated realization.retained
      realization.equation510Boundary z0)).trans ?_
  apply Finset.prod_congr rfl
  intro part _
  apply Finset.prod_congr rfl
  intro pair _
  exact realization.retainedActualComponentJoinedPair_interactionIndicator_eq Hprev part z0 pair

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
