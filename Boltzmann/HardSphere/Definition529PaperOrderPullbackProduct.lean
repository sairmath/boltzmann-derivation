module

public import Boltzmann.HardSphere.Definition514LiteralOverlapOrderSplit
public import Boltzmann.HardSphere.Definition529ActualComponentPaperTimePullback

/-!
# Paper-order product for actual pullbacks of one given time realization

The supplied original paper overlap-time realization has genuine interaction
and pre-collision certificates on the selected pair-composed edge pieces.
Its already constructed actual component pullbacks retain those numeric
times. The exact raw-O-atom reader identifies their time functions with the
layer-O-atom family used by the literal same-clock order-splitting theorem.

Consequently the original paper-order event is equivalent to the conjunction
of the ACTUAL pulled-back paper-order events, and its real indicator is their
finite product. No time matching is assumed: it is proved from the existing
pullback construction. Local times are not independently chosen.

This neither proves choice independence of original paper times nor
identifies the paper event with the certified whole-trajectory order factor.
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

private theorem actualPaperTime_family_eq
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    (realization.retainedActualComponentPaperOverlapTimeRealization
      Hprev part z0 times).overlapTime =
      fun atom => times.overlapTime
        (definition514ComponentLayerOverlapAtomFamilyEquiv
          realization.retainedExactFAtRoot Hprev ⟨part, atom⟩) := by
  funext atom
  calc
    _ = times.overlapTime
        (realization.retained.layerOAtom
          (definition514ComponentOverlapAtomFamilyEquiv realization.retainedExactFAtRoot
            Hprev ⟨part, atom.1⟩)) :=
      realization.retainedActualComponentPaperOverlapTimeRealization_overlapTime_family
        Hprev part z0 times atom
    _ = _ := by
      apply congrArg times.overlapTime
      apply Subtype.ext
      exact (definition514ComponentLayerOverlapAtomFamilyEquiv_apply_val
        realization.retainedExactFAtRoot Hprev ⟨part, atom⟩).symm

/-- The paper order of one GIVEN genuine original time realization splits
exactly over its constructed actual component pullbacks. No separately
chosen local time functions or additional clock equalities are supplied. -/
theorem retainedPaperOverlapOrderEvent_iff_actualComponentPullbacks :
    Definition57ExactPaperOverlapOrderEvent times ↔
      ∀ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        Definition57ExactPaperOverlapOrderEvent
          (realization.retainedActualComponentPaperOverlapTimeRealization
            Hprev part z0 times) := by
  have hsplit := definition514LiteralOverlapOrderEvent_iff_componentEvents
    realization.retainedExactFAtRoot Hprev times.overlapTime
  change Definition57OverlapOrderEvent realization.retained times.overlapTime ↔ _ at hsplit
  simpa only [Definition57ExactPaperOverlapOrderEvent,
    actualPaperTime_family_eq realization Hprev z0 times] using hsplit

/-- The original paper-order indicator is the finite product of the
indicators for these SAME certified-time pullbacks, including the residual
slot when its O-atom carrier is empty. -/
theorem retainedPaperOverlapOrderIndicator_eq_prod_actualComponentPullbacks :
    definition57PropositionIndicator (Definition57ExactPaperOverlapOrderEvent times) =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57PropositionIndicator
          (Definition57ExactPaperOverlapOrderEvent
            (realization.retainedActualComponentPaperOverlapTimeRealization
              Hprev part z0 times)) := by
  classical
  simp only [definition57PropositionIndicator]
  rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
  rw [realization.retainedPaperOverlapOrderEvent_iff_actualComponentPullbacks
    Hprev z0 times]
  split_ifs <;> rfl

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
