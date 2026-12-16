module

public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairEvent
public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairPartition
public import Boltzmann.HardSphere.Definition529ActualComponentPaperIndexing
public import Boltzmann.HardSphere.ExactPenroseEquation510TotalPaperIndicator

/-!
# Exact actual-component partition of paper-time support

The actual dependent family of component joined-pair indices is equivalent
to the ORIGINAL retained multiplicity-free carrier. The already proved
pointwise interaction equivalence therefore transports ALL pair events in
both directions. No termwise information is inferred from a scalar product.

The existing paper-time realization existence theorem identifies this exact
pair support with existence of the ORIGINAL paper times and with existence
on EVERY actual component. Thus failure of original support gives an actual
component whose existing total paper multiplier is zero. The whole product
identity follows on that off-support branch without any choice-independence
or contact-uniqueness premise.

The same original physical initial configuration, truncated dynamics,
stored carrier boundaries and inherited paper indexing are retained. Empty
local pair carriers and the residual component are included. No equality
between independently chosen time functions, certified/paper order bridge,
independent local configuration dependence or equation (5.59) is claimed.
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
    (Hprev : Finset ℕ) (z0 : Definition51FullConfiguration d N)

/-- Universal support on the ORIGINAL joined-pair carrier is exactly
universal support on every ACTUAL component carrier. The reverse direction
uses genuine sigma-carrier surjectivity, not an aggregate identity. -/
theorem retainedJoinedPairEvents_iff_all_actualComponents :
    (∀ pair : Definition57ExactJoinedClusterEdgePair realization.retained,
      Definition57ExactJoinedPairInteractionEvent realization.truncated
        realization.retained realization.equation510Boundary z0 pair) ↔
      ∀ (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
        (pair : Definition57ExactJoinedClusterEdgePair
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)),
        Definition57ExactJoinedPairInteractionEvent realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair := by
  constructor
  · intro allOriginal part pair
    exact (realization.retainedActualComponentJoinedPair_interactionEvent_iff
      Hprev part z0 pair).mp (allOriginal _)
  · intro allLocal pair
    obtain ⟨⟨part, localPair⟩, hpair⟩ :=
      (realization.retainedActualComponentJoinedPairFamilyEquiv Hprev).surjective pair
    rw [← hpair]
    change Definition57ExactJoinedPairInteractionEvent realization.truncated
      realization.retained realization.equation510Boundary z0
      (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        localPair)
    exact (realization.retainedActualComponentJoinedPair_interactionEvent_iff
      Hprev part z0 localPair).mpr (allLocal part localPair)

/-- Existence of ORIGINAL paper overlap times is equivalent to existence
on ALL actual components. This asserts existence only; no independently
chosen local times are assumed equal or compatible. -/
theorem retainedPaperOverlapTimeRealization_nonempty_iff_all_actualComponents :
    Nonempty (Definition57ExactPaperOverlapTimeRealization realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing) ↔
      ∀ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        Nonempty (Definition57ExactPaperOverlapTimeRealization realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part) z0
          (realization.retainedActualComponentPaperOAtomIndexing Hprev part)) := by
  rw [definition57ExactPaperOverlapTimeRealization_nonempty_iff_pairEvents]
  constructor
  · intro originalEvents part
    exact definition57ExactPaperOverlapTimeRealization_nonempty_iff_pairEvents.mpr
      ((realization.retainedJoinedPairEvents_iff_all_actualComponents Hprev z0).mp
        originalEvents part)
  · intro allTimes
    apply (realization.retainedJoinedPairEvents_iff_all_actualComponents Hprev z0).mpr
    intro part
    exact definition57ExactPaperOverlapTimeRealization_nonempty_iff_pairEvents.mp
      (allTimes part)

/-- Off ORIGINAL paper-time support, a genuine actual component has zero
total PAPER multiplier. Its unsupported carrier is obtained from the exact
existence equivalence, not from a converse finite-product argument. -/
theorem retainedActualComponentTotalPaperIndicatorProduct_exists_eq_zero_of_not_nonempty
    (unsupported : ¬ Nonempty (Definition57ExactPaperOverlapTimeRealization
      realization.truncated realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing)) :
    ∃ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      definition57ExactTotalPaperIndicatorProduct realization.truncated
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (realization.retainedActualComponentCarrierBoundary Hprev part) z0
        (realization.retainedActualComponentPaperOAtomIndexing Hprev part) = 0 := by
  have notAll : ¬ ∀ part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      Nonempty (Definition57ExactPaperOverlapTimeRealization realization.truncated
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (realization.retainedActualComponentCarrierBoundary Hprev part) z0
        (realization.retainedActualComponentPaperOAtomIndexing Hprev part)) := by
    intro allTimes
    exact unsupported
      ((realization.retainedPaperOverlapTimeRealization_nonempty_iff_all_actualComponents
        Hprev z0).mpr allTimes)
  obtain ⟨part, hpart⟩ := not_forall.mp notAll
  refine ⟨part, ?_⟩
  simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_right hpart]

/-- The existing total original PAPER multiplier factors exactly off its
paper-time support. Both sides vanish by their literal unsupported factors;
no time-selection or certified-order premise is needed in this branch. -/
theorem retainedTotalPaperIndicatorProduct_eq_prod_actualComponents_of_not_nonempty
    (unsupported : ¬ Nonempty (Definition57ExactPaperOverlapTimeRealization
      realization.truncated realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing)) :
    definition57ExactTotalPaperIndicatorProduct realization.truncated
        realization.retained realization.equation510Boundary z0
        realization.retainedPaperOAtomIndexing =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57ExactTotalPaperIndicatorProduct realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part) z0
          (realization.retainedActualComponentPaperOAtomIndexing Hprev part) := by
  have originalZero : definition57ExactTotalPaperIndicatorProduct realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing = 0 := by
    simp only [definition57ExactTotalPaperIndicatorProduct, dite_eq_right unsupported]
  obtain ⟨part, hzero⟩ :=
    realization.retainedActualComponentTotalPaperIndicatorProduct_exists_eq_zero_of_not_nonempty
      Hprev z0 unsupported
  rw [originalZero]
  symm
  exact Finset.prod_eq_zero (Finset.mem_univ part) hzero

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
