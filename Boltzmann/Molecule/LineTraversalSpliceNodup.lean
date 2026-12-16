module

public import Boltzmann.Molecule.LineTraversalSplice

/-!
# Nodup criteria for exact line-traversal splicing

This module gives exact sufficient conditions for the ordered edge and atom
lists of `RawIncidence.LineTraversal.splice` to remain duplicate-free.  It
uses the registered splice list formulas and keeps the bridge exclusions,
residual edge disjointness, and cross-traversal atom disjointness as explicit
hypotheses.

All domain-specific proofs of those exclusions and disjointness facts remain
the responsibility of the caller.  This module does not establish edge-fiber
coverage, endpoint selectors, `LineEndWellFormed`, or `LinePathWellFormed`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence.LineTraversal

/-- Exact sufficient conditions for one traversal splice to preserve edge
and atom nodup.  The domain-specific construction must separately prove the
three edge exclusions and cross-traversal atom disjointness. -/
theorem splice_nodup
    {M : RawIncidence}
    {lowerIncoming lowerTop upperBottom upperTop bridge : M.Edge}
    {lowerStart upperStart : M.Atom}
    (lower : M.LineTraversal lowerIncoming lowerStart lowerTop)
    (upper : M.LineTraversal upperBottom upperStart upperTop)
    (bridgeVia : M.ParentVia bridge upperStart (terminalAtom lower))
    (bridgeOwnerLower : M.lineOfEdge bridge = M.lineOfEdge lowerTop)
    (bridgeOwnerUpper : M.lineOfEdge bridge = M.lineOfEdge upperBottom)
    (lowerEdgesNodup : lower.edges.Nodup)
    (upperEdgesNodup : upper.edges.Nodup)
    (lowerAtomsNodup : lower.atoms.Nodup)
    (upperAtomsNodup : upper.atoms.Nodup)
    (bridgeNotLower : bridge ∉ edgesBeforeTop lower)
    (bridgeNotUpper : bridge ∉ upper.edges.tail)
    (edgeDisjoint : List.Disjoint (edgesBeforeTop lower) upper.edges.tail)
    (atomDisjoint : List.Disjoint lower.atoms upper.atoms) :
    (splice lower upper bridgeVia bridgeOwnerLower bridgeOwnerUpper).edges.Nodup ∧
      (splice lower upper bridgeVia bridgeOwnerLower
        bridgeOwnerUpper).atoms.Nodup := by
  constructor
  · rw [splice_edges, List.nodup_append']
    refine ⟨?_, ?_, ?_⟩
    · rw [edges_eq_edgesBeforeTop_append_top] at lowerEdgesNodup
      exact lowerEdgesNodup.of_append_left
    · exact List.nodup_cons.mpr ⟨bridgeNotUpper, upperEdgesNodup.tail⟩
    · rw [List.disjoint_cons_right]
      exact ⟨bridgeNotLower, edgeDisjoint⟩
  · rw [splice_atoms, List.nodup_append']
    exact ⟨lowerAtomsNodup, upperAtomsNodup, atomDisjoint⟩

end RawIncidence.LineTraversal

end Boltzmann.Molecule
