module

public import Boltzmann.HardSphere.Definition529PaperMultiplierPullbackProduct
public import Boltzmann.HardSphere.EdgePrecollisionWitnessIndependence
public import Boltzmann.HardSphere.Definition53EdgeContactTimeRigidity
public import Boltzmann.HardSphere.PaperOverlapTimeChoiceNonzeroRelativeVelocity

/-!
# Actual component total paper products on an explicit nonzero-velocity locus

ONE original reference paper-time realization and its displayed nonzero
relative velocities suffice. Every local actual contact is transported at
the SAME numeric time through the genuine joined-pair embedding. Its witness
is then compared with the original reference witness at that time. Thus the
original affine-contact uniqueness theorem fixes every local selector to
the already constructed reference pullback.

No local velocity inequality, virtual-phase isomorphism, time-matching
premise, or reduction-witness naturality premise is supplied. The resulting
component choice-independence laws remove the opaque choices in the existing
total PAPER indicators. Their finite product identity follows from the
proved product at the genuine reference pullbacks.

All statements remain conditional on `2 <= d`, positive diameter and the
explicit original reference-piece velocity inequalities. This neither
identifies certified order with paper order, proves independent local
configuration dependence, nor closes the physical operator formula (5.59).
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
    (Hprev : Finset ℕ) (z0 : Definition51FullConfiguration d N)
    (hdimension : 2 ≤ d) (hepsilon : 0 < epsilon)
    (reference : Definition57ExactPaperOverlapTimeRealization realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing)
    (hvelocity : ∀ atom : Definition57LayerOAtom realization.retained,
      Boltzmann.velocity
        ((reference.interaction atom).context.toDefinition53InteractionContext.firstEdgePiece
          (realization.equation510Boundary.joinedPair
            (realization.retainedPaperOAtomIndexing.joinedPair atom)).firstEdge).virtualPhase ≠
      Boltzmann.velocity
        ((reference.interaction atom).context.toDefinition53InteractionContext.secondEdgePiece
          (realization.equation510Boundary.joinedPair
            (realization.retainedPaperOAtomIndexing.joinedPair atom)).secondEdge).virtualPhase)

include hdimension hepsilon hvelocity

/-- Every actual local selector chooses the reference pullback time, solely
from the ORIGINAL reference velocity inequality and exact same-time transport. -/
theorem retainedActualComponentPaperOverlapTime_eq_of_originalNonzeroRelativeVelocity
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (requested : Definition57ExactPaperOverlapTimeRealization realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0
      (realization.retainedActualComponentPaperOAtomIndexing Hprev part))
    (atom : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    requested.overlapTime atom =
      (realization.retainedActualComponentPaperOverlapTimeRealization
        Hprev part z0 reference).overlapTime atom := by
  let sourceAtom := definition57ExactLayerOAtomSelectedSource
    (source := realization.retained)
    (target := definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part)
    (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) atom
  let localPair :=
    (realization.retainedActualComponentPaperOAtomIndexing Hprev part).joinedPair atom
  let elapsed := requested.overlapTime atom
  let originalTimed : Definition57ExactJoinedClusterEdgePair realization.retained → Prop :=
    fun pair => ∃ witness : Definition57ExactJoinedPairInteractionWitness realization.truncated
      realization.retained realization.equation510Boundary z0 pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        (realization.equation510Boundary.joinedPair pair).firstEdge
        (realization.equation510Boundary.joinedPair pair).secondEdge elapsed
  have embedded : originalTimed
      (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        localPair) :=
    (realization.retainedActualComponentJoinedPair_interactionPrecollision_iff
      Hprev part z0 localPair elapsed).mpr
        ⟨requested.interaction atom, requested.actualPrecollision atom⟩
  have hpair := realization.retainedActualComponentPaperOAtomIndexing_joinedPair_source
    Hprev part atom
  have original : originalTimed
      (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom) :=
    Eq.mp (congrArg originalTimed hpair) embedded
  obtain ⟨witness, hcontact⟩ := original
  have referenceContact : Definition53EdgePrecollisionAt
      (reference.interaction sourceAtom).context.toDefinition53InteractionContext
      (realization.equation510Boundary.joinedPair
        (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom)).firstEdge
      (realization.equation510Boundary.joinedPair
        (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom)).secondEdge
      elapsed :=
    (definition57FixedInteractionContext_edgePrecollisionAt_iff
      witness.context (reference.interaction sourceAtom).context
      (realization.equation510Boundary.joinedPair
        (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom)).firstEdge
      (realization.equation510Boundary.joinedPair
        (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom)).secondEdge
      elapsed).mp hcontact
  change elapsed = reference.overlapTime sourceAtom
  exact definition53EdgePrecollisionAt_time_unique_of_virtualVelocities_ne
    hdimension hepsilon
    (reference.interaction sourceAtom).context.toDefinition53InteractionContext
    (realization.equation510Boundary.joinedPair
      (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom)).firstEdge
    (realization.equation510Boundary.joinedPair
      (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom)).secondEdge
    referenceContact (reference.actualPrecollision sourceAtom) (hvelocity sourceAtom)

/-- The entire actual local time function is forced to be the genuine
reference pullback; no local phase or velocity premise is introduced. -/
theorem retainedActualComponentPaperOverlapTime_function_eq_of_originalNonzeroRelativeVelocity
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (requested : Definition57ExactPaperOverlapTimeRealization realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0
      (realization.retainedActualComponentPaperOAtomIndexing Hprev part)) :
    requested.overlapTime =
      (realization.retainedActualComponentPaperOverlapTimeRealization
        Hprev part z0 reference).overlapTime := by
  funext atom
  exact realization.retainedActualComponentPaperOverlapTime_eq_of_originalNonzeroRelativeVelocity
    Hprev z0 hdimension hepsilon reference hvelocity part requested atom

/-- The existing local paper-order choice-independence predicate is derived
for every actual component from the ONE original reference condition. -/
theorem retainedActualComponentPaperOverlapOrderChoiceIndependence_of_originalNonzeroRelativeVelocity
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition57ExactPaperOverlapOrderChoiceIndependence
      (truncated := realization.truncated)
      (boundary := realization.retainedActualComponentCarrierBoundary Hprev part)
      (z0 := z0)
      (indexing := realization.retainedActualComponentPaperOAtomIndexing Hprev part) := by
  intro first second
  change Definition57OverlapOrderEvent
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part) first.overlapTime ↔
    Definition57OverlapOrderEvent
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part) second.overlapTime
  rw [realization.retainedActualComponentPaperOverlapTime_function_eq_of_originalNonzeroRelativeVelocity
    Hprev z0 hdimension hepsilon reference hvelocity part first,
    realization.retainedActualComponentPaperOverlapTime_function_eq_of_originalNonzeroRelativeVelocity
    Hprev z0 hdimension hepsilon reference hvelocity part second]

/-- Each existing total component PAPER product equals its genuine reference
pullback value, with choice independence derived rather than assumed. -/
theorem retainedActualComponentTotalPaperIndicatorProduct_eq_pullback_of_originalNonzeroRelativeVelocity
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    definition57ExactTotalPaperIndicatorProduct realization.truncated
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (realization.retainedActualComponentCarrierBoundary Hprev part) z0
        (realization.retainedActualComponentPaperOAtomIndexing Hprev part) =
      definition57ExactPaperIndicatorProductAtRealization realization.truncated
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (realization.retainedActualComponentCarrierBoundary Hprev part)
        (realization.retainedActualComponentPaperOverlapTimeRealization
          Hprev part z0 reference) :=
  definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_choiceIndependence
    (realization.retainedActualComponentPaperOverlapOrderChoiceIndependence_of_originalNonzeroRelativeVelocity
      Hprev z0 hdimension hepsilon reference hvelocity part)
    (realization.retainedActualComponentPaperOverlapTimeRealization
      Hprev part z0 reference)

/-- The existing total original PAPER multiplier factors into the existing
total actual-component PAPER multipliers under the explicit original
nonzero-relative-velocity condition. Original physical configurations and
truncated dynamics are unchanged, including the empty residual convention. -/
theorem retainedTotalPaperIndicatorProduct_eq_prod_actualComponents_of_nonzeroRelativeVelocity :
    definition57ExactTotalPaperIndicatorProduct realization.truncated
        realization.retained realization.equation510Boundary z0
        realization.retainedPaperOAtomIndexing =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57ExactTotalPaperIndicatorProduct realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part) z0
          (realization.retainedActualComponentPaperOAtomIndexing Hprev part) := by
  calc
    _ = definition57ExactPaperIndicatorProductAtRealization realization.truncated
        realization.retained realization.equation510Boundary reference :=
      definition57ExactTotalPaperIndicatorProduct_eq_atRealization_of_nonzeroRelativeVelocity
        hdimension hepsilon reference hvelocity reference
    _ = ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        definition57ExactPaperIndicatorProductAtRealization realization.truncated
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (realization.retainedActualComponentCarrierBoundary Hprev part)
          (realization.retainedActualComponentPaperOverlapTimeRealization
            Hprev part z0 reference) :=
      realization.retainedPaperIndicatorProductAtRealization_eq_prod_actualComponentPullbacks
        Hprev z0 reference
    _ = _ := by
      apply Finset.prod_congr rfl
      intro part _
      exact (realization.retainedActualComponentTotalPaperIndicatorProduct_eq_pullback_of_originalNonzeroRelativeVelocity
        Hprev z0 hdimension hepsilon reference hvelocity part).symm

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
