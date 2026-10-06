module

public import Boltzmann.HardSphere.Definition529ActualComponentJoinedPairTimedEvent
public import Boltzmann.HardSphere.Definition529ActualComponentPaperIndexing

/-!
# Actual component pullback of given paper overlap times

A GIVEN original paper overlap-time realization supplies an interaction
witness and an actual selected pre-collision time for each individual O-atom.
The genuine forest-derived indexing commutes with the actual full joined-pair
embedding. Timed interaction transport therefore constructs the required
local witness at EXACTLY that original time, with either presentation order.

The local time function is a literal pullback, not a fresh pre-collision
choice. Choice is used only for a context/interaction witness at the already
fixed time. No time uniqueness, first-time property, choice independence,
independent local flow, or certified-versus-paper order identification is
assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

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
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (z0 : Definition51FullConfiguration d N)
    (times : Definition57ExactPaperOverlapTimeRealization realization.truncated
      realization.retained realization.equation510Boundary z0
      realization.retainedPaperOAtomIndexing)

private theorem actualPaperTime_has_localWitness
    (atom : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    let pair := (realization.retainedActualComponentPaperOAtomIndexing Hprev part).joinedPair atom
    let elapsed := times.overlapTime
      (definition57ExactLayerOAtomSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) atom)
    ∃ witness : Definition57ExactJoinedPairInteractionWitness realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0 pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        ((realization.retainedActualComponentCarrierBoundary Hprev part).joinedPair pair).firstEdge
        ((realization.retainedActualComponentCarrierBoundary Hprev part).joinedPair pair).secondEdge
        elapsed := by
  let sourceAtom := definition57ExactLayerOAtomSelectedSource
    (source := realization.retained)
    (target := definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part)
    (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) atom
  let localPair :=
    (realization.retainedActualComponentPaperOAtomIndexing Hprev part).joinedPair atom
  let elapsed := times.overlapTime sourceAtom
  let originalTimed : Definition57ExactJoinedClusterEdgePair realization.retained → Prop :=
    fun pair => ∃ witness : Definition57ExactJoinedPairInteractionWitness realization.truncated
      realization.retained realization.equation510Boundary z0 pair,
      Definition53EdgePrecollisionAt witness.context.toDefinition53InteractionContext
        (realization.equation510Boundary.joinedPair pair).firstEdge
        (realization.equation510Boundary.joinedPair pair).secondEdge elapsed
  have originalWitness : originalTimed
      (realization.retainedPaperOAtomIndexing.joinedPair sourceAtom) :=
    ⟨times.interaction sourceAtom, times.actualPrecollision sourceAtom⟩
  have hpair := realization.retainedActualComponentPaperOAtomIndexing_joinedPair_source
    Hprev part atom
  exact (realization.retainedActualComponentJoinedPair_interactionPrecollision_iff
    Hprev part z0 localPair elapsed).mp
      (Eq.mpr (congrArg originalTimed hpair) originalWitness)

/-- Pull the GIVEN original physical paper times to an actual component.
Every local interaction witness is constructed at the unchanged original
time using the actual indexing square and timed edge-presentation transport. -/
def retainedActualComponentPaperOverlapTimeRealization :
    Definition57ExactPaperOverlapTimeRealization realization.truncated
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (realization.retainedActualComponentCarrierBoundary Hprev part) z0
      (realization.retainedActualComponentPaperOAtomIndexing Hprev part) where
  interaction atom :=
    Classical.choose (actualPaperTime_has_localWitness realization Hprev part z0 times atom)
  overlapTime atom := times.overlapTime
    (definition57ExactLayerOAtomSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) atom)
  actualPrecollision atom :=
    Classical.choose_spec (actualPaperTime_has_localWitness realization Hprev part z0 times atom)

/-- The actual component time is literally the supplied original time at
its true decoded O-atom. No time is selected by the new witness choice. -/
theorem retainedActualComponentPaperOverlapTimeRealization_overlapTime
    (atom : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    (realization.retainedActualComponentPaperOverlapTimeRealization
      Hprev part z0 times).overlapTime atom =
      times.overlapTime
        (definition57ExactLayerOAtomSelectedSource
          (source := realization.retained)
          (target := definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
          atom) := rfl

/-- Exact raw-family reader connecting the physical pullback to the
pre-existing actual O-atom partition used by the same-clock order theorem. -/
theorem retainedActualComponentPaperOverlapTimeRealization_overlapTime_family
    (atom : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    (realization.retainedActualComponentPaperOverlapTimeRealization
      Hprev part z0 times).overlapTime atom =
      times.overlapTime
        (realization.retained.layerOAtom
          (definition514ComponentOverlapAtomFamilyEquiv realization.retainedExactFAtRoot
            Hprev ⟨part, atom.1⟩)) := by
  rw [realization.retainedActualComponentPaperOverlapTimeRealization_overlapTime]
  rw [realization.retainedActualComponentPaperOAtomIndexing_sourceAtom_eq]

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
