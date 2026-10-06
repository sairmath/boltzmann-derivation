module

public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairEmbedding

/-!
# Actual restriction gives both possible joined-pair presentation orders

The local and original carrier boundaries can choose their ordered edge
presentations independently. Their actual unordered pair relation proves
that the original presentation is either the pointwise image of the local
one or its reversal. No alignment choice, relabeling of the whole ambient
molecule, or interaction hypothesis is assumed.

Both endpoint fields retain the full cluster-owned deleted edge. Merely
mapping the cluster-owner pair would not suffice for this conclusion.
This does not yet transport the represented reconstructed raw edges or
their physical interaction witnesses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Independently supplied presentations of the ACTUAL restricted joined
pair are aligned or swapped under its genuine full-edge embedding. -/
theorem definition57ExactJoinedPairPresentation_selectedSource_aligned_or_swapped
    {N ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)
    (sourceBoundary : Definition57ExactEquation510CarrierBoundary N ell source)
    (targetBoundary : Definition57ExactEquation510CarrierBoundary N ell target)
    (pair : Definition57ExactJoinedClusterEdgePair target) :
    let localPresentation := targetBoundary.joinedPair pair
    let originalPresentation := sourceBoundary.joinedPair
      (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource restriction pair)
    (originalPresentation.first =
        definition57ExactClusterEdgeEmbeddingSelectedSource restriction localPresentation.first ∧
      originalPresentation.second =
        definition57ExactClusterEdgeEmbeddingSelectedSource restriction localPresentation.second) ∨
    (originalPresentation.first =
        definition57ExactClusterEdgeEmbeddingSelectedSource restriction localPresentation.second ∧
      originalPresentation.second =
        definition57ExactClusterEdgeEmbeddingSelectedSource restriction localPresentation.first) := by
  let localPresentation := targetBoundary.joinedPair pair
  let originalPresentation := sourceBoundary.joinedPair
    (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource restriction pair)
  let edgeEmbedding := definition57ExactClusterEdgeEmbeddingSelectedSource restriction
  apply Sym2.eq_iff.mp
  calc
    Sym2.mk originalPresentation.first originalPresentation.second =
        (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource restriction pair).1 :=
      originalPresentation.pair_eq.symm
    _ = Sym2.map edgeEmbedding pair.1 := rfl
    _ = Sym2.mk (edgeEmbedding localPresentation.first)
        (edgeEmbedding localPresentation.second) :=
      (congrArg (Sym2.map edgeEmbedding) localPresentation.pair_eq).trans
        (Sym2.map_mk _ _ _)

end

end Boltzmann.HardSphere
