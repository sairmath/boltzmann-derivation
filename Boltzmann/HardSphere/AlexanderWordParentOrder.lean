module

public import Boltzmann.HardSphere.AlexanderWordEdgePorts

/-!
# Derived acyclic parent order of the literal word incidence

Two opposite temporal ports on the SAME gap are adjacent visits of the
SAME physical particle. Their strictly increasing local enumeration gives
strict chronological word-position order. Every actual parent step thus
decreases chronological rank toward its child, ruling out parent cycles
without an acyclicity or source-molecule premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- The top/earlier and bottom/later port of one actual gap occur in
strict chronological order on its same physical particle line. -/
theorem portAtom_lt_of_opposite_sides {p q : Port word}
    (edge : portEdge word p = portEdge word q)
    (bottom : portSide word p = .bottom) (top : portSide word q = .top) :
    portAtom word q < portAtom word p := by
  rcases p with ⟨i, k, s⟩
  rcases q with ⟨j, l, t⟩
  have owner : i = j := congrArg (fun e : Edge word => e.1) edge
  subst j
  have isBottom : s = false := by cases s <;> simp_all [portSide]
  have isTop : t = true := by cases t <;> simp_all [portSide]
  subst s
  subst t
  have slots := congrArg (fun e : Edge word => e.2.val) edge
  have ordered : l < k := by
    change l.val < k.val
    simp [portEdge] at slots
    omega
  exact visitAt_strictMono word i ordered

/-- Every actual source parent bond has a strictly earlier child. This
uses its two oriented ports and actual adjacent gap, not atom cardinalities. -/
theorem parent_rank_lt {parent child : (incidence word).Atom}
    (step : (incidence word).Parent parent child) : child.val < parent.val := by
  obtain ⟨edge, _bond, bottom, top⟩ := step
  obtain ⟨p, pAtom, pSide, pEdge⟩ := ((incidence word).edgeAtAtomOnSide_iff parent .bottom edge).mp bottom
  obtain ⟨q, qAtom, qSide, qEdge⟩ := ((incidence word).edgeAtAtomOnSide_iff child .top edge).mp top
  obtain ⟨p, rfl⟩ := (portNaming word).surjective p
  obtain ⟨q, rfl⟩ := (portNaming word).surjective q
  have same : portEdge word p = portEdge word q := by
    apply (edgeNaming word).injective
    simpa using pEdge.trans qEdge.symm
  have ordered := portAtom_lt_of_opposite_sides word same
    (by simpa using pSide) (by simpa using qSide)
  have parentValue : portAtom word p = parent.val := by simpa using congrArg Identity.val pAtom
  have childValue : portAtom word q = child.val := by simpa using congrArg Identity.val qAtom
  simpa only [parentValue, childValue] using ordered

/-- Parent acyclicity is derived from the actual chronological rank; no
source acyclicity, line-path certificate or layer law is assumed. -/
theorem parentAcyclic : (incidence word).ParentAcyclic := by
  have rankOrder {a b : (incidence word).Atom}
      (chain : Relation.TransGen (incidence word).Parent a b) : b.val < a.val := by
    induction chain with
    | single step => exact parent_rank_lt word step
    | tail _ step earlier => exact (parent_rank_lt word step).trans earlier
  intro atom cycle
  exact (lt_irrefl atom.val) (rankOrder cycle)

end Boltzmann.HardSphere.AlexanderWordIncidence
