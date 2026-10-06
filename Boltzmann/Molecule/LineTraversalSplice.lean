module

public import Boltzmann.Molecule.LinePath

/-!
# Exact surgery for oriented line traversals

This module supplies the local list-level surgery needed to join two
`RawIncidence.LineTraversal` certificates through one oriented parent bond.
The construction removes the lower traversal's final top edge, replaces the
upper traversal's incoming bottom edge by the bridge, and records the bridge
exactly once.  Its edge and atom list laws preserve traversal order.

These operations do not establish list nodup, edge-fiber coverage,
`LineEndWellFormed`, or `LinePathWellFormed`.  Those global properties require
separate disjointness and exact-coverage proofs for the incidence under study.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence.LineTraversal

/-- The terminal atom of a traversal, immediately below its final top edge. -/
def terminalAtom {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom} :
    M.LineTraversal incoming atom top → M.Atom
  | .finish _ => atom
  | .step _ _ rest => terminalAtom rest

/-- All traversal edges except the final top edge, in traversal order. -/
def edgesBeforeTop {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom} :
    M.LineTraversal incoming atom top → List M.Edge
  | .finish _ => [incoming]
  | .step _ _ rest => incoming :: edgesBeforeTop rest

/-- The full edge list splits into the proper prefix and the final top edge. -/
theorem edges_eq_edgesBeforeTop_append_top {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    walk.edges = edgesBeforeTop walk ++ [top] := by
  induction walk with
  | finish => rfl
  | step _ _ rest ih =>
      simp only [edges, edgesBeforeTop, List.cons_append, ih]

/-- Replace only the incoming edge of a traversal.  The replacement must have
the same bottom incidence at the initial atom and the same line owner. -/
def replaceIncoming {M : RawIncidence}
    {oldIncoming newIncoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal oldIncoming atom top)
    (newBottom : M.EdgeAtAtomOnSide atom .bottom newIncoming)
    (newOwner : M.lineOfEdge newIncoming = M.lineOfEdge oldIncoming) :
    M.LineTraversal newIncoming atom top :=
  match walk with
  | .finish serial => .finish
      ⟨newBottom, serial.2.1, newOwner.trans serial.2.2⟩
  | .step serial parentVia rest => .step
      ⟨newBottom, serial.2.1, newOwner.trans serial.2.2⟩
      parentVia rest

/-- Replacing the incoming edge changes exactly the head of the edge list. -/
@[simp] theorem replaceIncoming_edges {M : RawIncidence}
    {oldIncoming newIncoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal oldIncoming atom top)
    (newBottom : M.EdgeAtAtomOnSide atom .bottom newIncoming)
    (newOwner : M.lineOfEdge newIncoming = M.lineOfEdge oldIncoming) :
    (replaceIncoming walk newBottom newOwner).edges =
      newIncoming :: walk.edges.tail := by
  cases walk <;> rfl

/-- Replacing the incoming edge leaves the complete atom list unchanged. -/
@[simp] theorem replaceIncoming_atoms {M : RawIncidence}
    {oldIncoming newIncoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal oldIncoming atom top)
    (newBottom : M.EdgeAtAtomOnSide atom .bottom newIncoming)
    (newOwner : M.lineOfEdge newIncoming = M.lineOfEdge oldIncoming) :
    (replaceIncoming walk newBottom newOwner).atoms = walk.atoms := by
  cases walk <;> rfl

/-- Splice two oriented traversals through one new parent bond.  The final
edge of the lower traversal and the incoming edge of the upper traversal are
deleted; the bridge occurs exactly once. -/
def splice {M : RawIncidence}
    {lowerIncoming lowerTop upperBottom upperTop bridge : M.Edge}
    {lowerStart upperStart : M.Atom}
    (lower : M.LineTraversal lowerIncoming lowerStart lowerTop)
    (upper : M.LineTraversal upperBottom upperStart upperTop)
    (bridgeVia : M.ParentVia bridge upperStart (terminalAtom lower))
    (bridgeOwnerLower : M.lineOfEdge bridge = M.lineOfEdge lowerTop)
    (bridgeOwnerUpper : M.lineOfEdge bridge = M.lineOfEdge upperBottom) :
    M.LineTraversal lowerIncoming lowerStart upperTop :=
  match lower with
  | .finish serial =>
      .step
        ⟨serial.1, bridgeVia.2.2,
          serial.2.2.trans bridgeOwnerLower.symm⟩
        bridgeVia
        (replaceIncoming upper bridgeVia.2.1 bridgeOwnerUpper)
  | .step serial parentVia rest =>
      .step serial parentVia
        (splice rest upper bridgeVia bridgeOwnerLower bridgeOwnerUpper)

/-- Exact ordered edge law for traversal splicing. -/
theorem splice_edges {M : RawIncidence}
    {lowerIncoming lowerTop upperBottom upperTop bridge : M.Edge}
    {lowerStart upperStart : M.Atom}
    (lower : M.LineTraversal lowerIncoming lowerStart lowerTop)
    (upper : M.LineTraversal upperBottom upperStart upperTop)
    (bridgeVia : M.ParentVia bridge upperStart (terminalAtom lower))
    (bridgeOwnerLower : M.lineOfEdge bridge = M.lineOfEdge lowerTop)
    (bridgeOwnerUpper : M.lineOfEdge bridge = M.lineOfEdge upperBottom) :
    (splice lower upper bridgeVia bridgeOwnerLower bridgeOwnerUpper).edges =
      edgesBeforeTop lower ++ bridge :: upper.edges.tail := by
  induction lower with
  | finish => simp [splice, edgesBeforeTop]
  | step serial parentVia rest ih =>
      simp only [splice, edges, edgesBeforeTop, List.cons_append]
      congr 1
      exact ih bridgeVia bridgeOwnerLower

/-- Exact ordered atom law for traversal splicing.  This theorem does not
assert the disjointness needed for global atom nodup. -/
theorem splice_atoms {M : RawIncidence}
    {lowerIncoming lowerTop upperBottom upperTop bridge : M.Edge}
    {lowerStart upperStart : M.Atom}
    (lower : M.LineTraversal lowerIncoming lowerStart lowerTop)
    (upper : M.LineTraversal upperBottom upperStart upperTop)
    (bridgeVia : M.ParentVia bridge upperStart (terminalAtom lower))
    (bridgeOwnerLower : M.lineOfEdge bridge = M.lineOfEdge lowerTop)
    (bridgeOwnerUpper : M.lineOfEdge bridge = M.lineOfEdge upperBottom) :
    (splice lower upper bridgeVia bridgeOwnerLower bridgeOwnerUpper).atoms =
      lower.atoms ++ upper.atoms := by
  induction lower with
  | finish => simp [splice]
  | step serial parentVia rest ih =>
      simp only [splice, atoms, List.cons_append]
      congr 1
      exact ih bridgeVia bridgeOwnerLower

end RawIncidence.LineTraversal

end Boltzmann.Molecule
