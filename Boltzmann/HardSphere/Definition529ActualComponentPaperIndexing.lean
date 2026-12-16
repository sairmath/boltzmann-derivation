module

public import Boltzmann.HardSphere.ExactPenroseEquation510PaperOrderFactorBoundary
public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairEmbedding
public import Boltzmann.HardSphere.Definition529ActualComponentCarrierBoundary

/-!
# Genuine paper O-atom indexing for actual component restrictions

The original retained exact-F representative already certifies the literal
deleted-cluster multigraph forest. Every actual Definition-5.14 component
inherits that forest through its genuine component restriction, including
the residual union and empty component selections. Thus the existing
forest-to-paper-indexing theorem supplies both original and local indices
without a new forest or indexing assumption.

The actual embedding of each local joined-pair index commutes with the
original individual-O-atom index because the FULL unordered cluster-edge
pair is preserved. This is not merely equality of its two cluster owners.
The source-atom reader also identifies the existing raw O-atom family map.
No overlap time is chosen, and no order-choice independence or comparison
with the certified whole-trajectory order factor is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- The supplied original exact-F representative already has the genuine
loop-free, parallel-free paper O-atom indexing, by its literal forest clause. -/
theorem retainedPaperOAtomIndexing :
    Definition57ExactPaperOAtomIndexing realization.retained :=
  definition57ExactPaperOAtomIndexing_of_forest realization.retained
    realization.retained_isF.1.2.2.2.2.2

variable (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))

/-- The actual component's literal deleted-cluster graph inherits the
original forest through the full selected-component graph isomorphism. -/
theorem retainedActualComponent_clusterGraphIsForest :
    Definition57ExactClusterGraphIsForest
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule := by
  exact (definition514ActualComponentRestriction realization.retainedExactFAtRoot
    Hprev part).deletedClusterGraph_isForest_of_source
      realization.retained_isF.1.2.2.2.2.2

/-- Paper indexing on each actual component, constructed from the proved
inherited forest rather than an independently supplied indexing package. -/
theorem retainedActualComponentPaperOAtomIndexing :
    Definition57ExactPaperOAtomIndexing
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part) :=
  definition57ExactPaperOAtomIndexing_of_forest
    (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part)
    (realization.retainedActualComponent_clusterGraphIsForest Hprev part)

/-- The actual selected source layer O-atom reads exactly the existing raw
O-atom family map. It is therefore the same atom used by the same-clock
layer-O-atom family, without importing any clock or event predicate. -/
theorem retainedActualComponentPaperOAtomIndexing_sourceAtom_eq
    (atom : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    definition57ExactLayerOAtomSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        atom =
      realization.retained.layerOAtom
        (definition514ComponentOverlapAtomFamilyEquiv realization.retainedExactFAtRoot
          Hprev ⟨part, atom.1⟩) := by
  apply Subtype.ext
  apply Subtype.ext
  change ((definition514ActualComponentRestriction realization.retainedExactFAtRoot
      Hprev part).atomEquiv.symm atom.1.1).1 =
    definition514ComponentAtomEmbedding realization.retainedExactFAtRoot Hprev part atom.1.1
  exact definition514ActualComponentRestriction_atom_source
    realization.retainedExactFAtRoot Hprev part atom.1.1

/-- The local paper index, embedded by the SAME actual joined-pair map,
is the original paper index of the actual selected source O-atom. The full
unordered cluster-owned edge pair, including its raw segments, is retained. -/
theorem retainedActualComponentPaperOAtomIndexing_joinedPair_source
    (atom : Definition57LayerOAtom
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
        ((realization.retainedActualComponentPaperOAtomIndexing Hprev part).joinedPair atom) =
      realization.retainedPaperOAtomIndexing.joinedPair
        (definition57ExactLayerOAtomSelectedSource
          (source := realization.retained)
          (target := definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part)
          (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
          atom) := by
  apply Subtype.ext
  exact definition57ExactOAtomClusterEdgePair_selectedSource
    (source := realization.retained)
    (target := definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part)
    (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part) atom

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
