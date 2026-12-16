module

public import Boltzmann.HardSphere.ExactPenroseEquation510JoinedPairTransport

/-!
# Presentation dichotomy for transported joined pairs

A carrier boundary presents each unordered joined cluster-edge pair by an
ordered first and second endpoint.  Transport preserves the underlying
unordered pair, but it does not canonically preserve that presentation order.
This module records the exact consequence: the target presentation of a
transported pair is either aligned with the transported source presentation or
is its swap.

The result is independent of any docking or presentation-alignment input.
-/

@[expose] public section

namespace Boltzmann.HardSphere

variable {N ell : ℕ}

/-- The target presentation of a transported unordered joined pair is either
the pointwise transport of the source presentation or its swap. -/
theorem definition57ExactJoinedPairPresentation_aligned_or_swapped
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule)
    (pair : Definition57ExactJoinedClusterEdgePair source) :
    let sourcePresentation := (family source).joinedPair pair
    let targetPresentation := (family target).joinedPair
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair)
    (targetPresentation.first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.first ∧
      targetPresentation.second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.second) ∨
    (targetPresentation.first =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.second ∧
      targetPresentation.second =
        definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          sourcePresentation.first) := by
  dsimp only
  apply Sym2.eq_iff.mp
  calc
    Sym2.mk
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).first
        ((family target).joinedPair
          (definition57ExactJoinedClusterEdgePairEquiv
            relabeling.dataIso.incidenceIso pair)).second =
      (definition57ExactJoinedClusterEdgePairEquiv
        relabeling.dataIso.incidenceIso pair).1 :=
      ((family target).joinedPair
        (definition57ExactJoinedClusterEdgePairEquiv
          relabeling.dataIso.incidenceIso pair)).pair_eq.symm
    _ = Sym2.map
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso)
        pair.1 := rfl
    _ = Sym2.map
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso)
        (Sym2.mk ((family source).joinedPair pair).first
          ((family source).joinedPair pair).second) := by
      rw [← ((family source).joinedPair pair).pair_eq]
    _ = Sym2.mk
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((family source).joinedPair pair).first)
        (definition57ExactClusterEdgeEquiv relabeling.dataIso.incidenceIso
          ((family source).joinedPair pair).second) := by
      rw [Sym2.map_mk]

end Boltzmann.HardSphere
