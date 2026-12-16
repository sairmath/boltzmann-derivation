module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# The exact component-count step in the actual layer rank budget

Locked source: arXiv:2408.07818v3, printed page 93, Proposition 9.8,
Part 3: the number of removed C-atoms is charged to the sum of the
original cluster recollision numbers, then to the original layer rank.


This file proves the first missing carrier identity in that comparison.
The existing map from C-skeleton clusters plus collision-free original
lines onto collision-only line-graph components is actually bijective.
The inverse chooses a collision on a nonempty collision line and uses its
literal C-skeleton cluster. Existing deleted-cluster identities prove
independence of that choice. A collision-free line keeps its own identity;
this includes O-only lines and isolated original empty lines.

The final equality isolates the remaining rank discrepancy as an exact
bond/line count. It does NOT assert that this discrepancy vanishes, nor
the final sum-of-exact-layer-cluster-ranks bound. The still-needed step is
the reverse of the existing sharpened bond/line counting inequality,
followed by the actual layer-cut rank transport. No O-deletion result,
rank comparison, component equality, or empty-line exclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerClusterRankBudget

open Boltzmann.Combinatorics

noncomputable section

private theorem skeletonCluster_eq_of_onLine
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (bottom : M.AtomsHaveTwoBottomPorts) (line : M.Line)
    (first second : M.CAtom)
    (firstOn : M.AtomOnLine first.1 line)
    (secondOn : M.AtomOnLine second.1 line) :
    M.cSkeletonClusterOf path first = M.cSkeletonClusterOf path second := by
  obtain ⟨firstPort, firstAtom, firstLine⟩ := firstOn
  obtain ⟨secondPort, secondAtom, secondLine⟩ := secondOn
  have firstIncident : M.EdgeAtAtomOnSide first.1 (M.portSide firstPort)
      (M.portEdge firstPort) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨firstPort, firstAtom, rfl, rfl⟩
  have secondIncident : M.EdgeAtAtomOnSide second.1 (M.portSide secondPort)
      (M.portEdge secondPort) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨secondPort, secondAtom, rfl, rfl⟩
  apply (M.cSkeletonClusterOf_eq_iff_deletedClusterOfCAtom_eq
    path bottom first second).mpr
  calc
    M.deletedClusterOfCAtom bottom first =
        M.deletedClusterOfEdge (M.portEdge firstPort) :=
      (M.deletedClusterOfCAtom_eq bottom first firstIncident).symm
    _ = M.deletedClusterOfEdge (M.portEdge secondPort) :=
      M.deletedClusterOfEdge_eq_of_lineOfEdge_eq path
        (firstLine.trans secondLine.symm)
    _ = M.deletedClusterOfCAtom bottom second :=
      M.deletedClusterOfCAtom_eq bottom second secondIncident

private def lineClusterTag (M : RawIncidence)
    (path : M.LinePathWellFormed) (line : M.Line) :
    M.CSkeletonCluster path ⊕ {line : M.Line // line ∈ M.collisionFreeLines} := by
  classical
  exact if nonempty : (M.collisionsOnLine line).Nonempty then
    .inl (M.cSkeletonClusterOf path
      ⟨Classical.choose nonempty,
        ((M.mem_collisionsOnLine line _).mp (Classical.choose_spec nonempty)).2⟩)
  else .inr ⟨line, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.not_nonempty_iff_eq_empty.mp nonempty⟩⟩

private theorem lineClusterTag_eq_collision
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (bottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) (atom : M.CAtom)
    (onLine : M.AtomOnLine atom.1 line) :
    lineClusterTag M path line = Sum.inl (M.cSkeletonClusterOf path atom) := by
  classical
  have nonempty : (M.collisionsOnLine line).Nonempty :=
    ⟨atom.1, (M.mem_collisionsOnLine line atom.1).mpr ⟨onLine, atom.2⟩⟩
  rw [lineClusterTag, dite_eq_left nonempty]
  congr 1
  exact skeletonCluster_eq_of_onLine M path bottom line _ atom
    ((M.mem_collisionsOnLine line _).mp (Classical.choose_spec nonempty)).1 onLine

private theorem lineClusterTag_eq_free
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (line : {line : M.Line // line ∈ M.collisionFreeLines}) :
    lineClusterTag M path line.1 = Sum.inr line := by
  classical
  have empty : M.collisionsOnLine line.1 = ∅ :=
    (Finset.mem_filter.mp line.2).2
  rw [lineClusterTag, dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr empty)]

private theorem lineClusterTag_eq_of_adjacent
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (bottom : M.AtomsHaveTwoBottomPorts) {first second : M.Line}
    (adjacent : (M.cCollisionLineGraph bottom).Adjacent first second) :
    lineClusterTag M path first = lineClusterTag M path second := by
  obtain ⟨atom, endpoints⟩ := adjacent
  have participates (port : M.Port) (member : port ∈ M.bottomPortsAt atom.1) :
      M.AtomOnLine atom.1 (M.lineOfEdge (M.portEdge port)) :=
    ⟨port, ((M.mem_bottomPortsAt atom.1 port).mp member).1, rfl⟩
  have firstOn := participates (M.bottomPortPair bottom atom.1).first
    (M.bottomPortPair bottom atom.1).first_mem
  have secondOn := participates (M.bottomPortPair bottom atom.1).second
    (M.bottomPortPair bottom atom.1).second_mem
  have ordered :
      (M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom.1).first) = first ∧
        M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom.1).second) = second) ∨
      (M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom.1).first) = second ∧
        M.lineOfEdge (M.portEdge (M.bottomPortPair bottom atom.1).second) = first) :=
    Sym2.eq_iff.mp endpoints
  rcases ordered with ⟨first_eq, second_eq⟩ | ⟨first_eq, second_eq⟩
  · rw [lineClusterTag_eq_collision M path bottom first atom (first_eq ▸ firstOn),
      lineClusterTag_eq_collision M path bottom second atom (second_eq ▸ secondOn)]
  · rw [lineClusterTag_eq_collision M path bottom first atom (second_eq ▸ secondOn),
      lineClusterTag_eq_collision M path bottom second atom (first_eq ▸ firstOn)]

private theorem lineClusterTag_eq_of_sameComponent
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (bottom : M.AtomsHaveTwoBottomPorts) {first second : M.Line}
    (same : (M.cCollisionLineGraph bottom).SameComponent first second) :
    lineClusterTag M path first = lineClusterTag M path second := by
  induction same with
  | rel first second adjacent =>
      exact lineClusterTag_eq_of_adjacent M path bottom adjacent
  | refl line => rfl
  | symm first second related ih => exact ih.symm
  | trans first middle last firstPath secondPath firstIH secondIH =>
      exact firstIH.trans secondIH

/-- The original collision-only line components are exactly the actual
C-skeleton clusters together with the separate collision-free lines.
No atom-free or O-only line is discarded. -/
def cCollisionComponentEquivSkeletonOrFree
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.CSkeletonCluster path ⊕ {line : M.Line // line ∈ M.collisionFreeLines}) ≃
      (M.cCollisionLineGraph bottom).Component := by
  classical
  let source : (M.CSkeletonCluster path ⊕
      {line : M.Line // line ∈ M.collisionFreeLines}) →
      (M.cCollisionLineGraph bottom).Component := fun entry =>
    match entry with
    | .inl cluster => (M.cCollisionLineGraph bottom).componentOf
        (M.lineOfAtom bottom (Quotient.out cluster).1)
    | .inr line => (M.cCollisionLineGraph bottom).componentOf line.1
  let tag : (M.cCollisionLineGraph bottom).Component →
      (M.CSkeletonCluster path ⊕ {line : M.Line // line ∈ M.collisionFreeLines}) :=
    Quotient.lift (lineClusterTag M path)
      (fun _ _ same => lineClusterTag_eq_of_sameComponent M path bottom same)
  have leftInverse : Function.LeftInverse tag source := by
    intro entry
    cases entry with
    | inl cluster =>
        change lineClusterTag M path
          (M.lineOfAtom bottom (Quotient.out cluster).1) = Sum.inl cluster
        rw [lineClusterTag_eq_collision M path bottom _ (Quotient.out cluster)
          ((M.mem_linesAtAtom _ _).mp
            (M.lineOfAtom_mem_linesAtAtom bottom (Quotient.out cluster).1))]
        exact congrArg Sum.inl (Quotient.out_eq cluster)
    | inr line => exact lineClusterTag_eq_free M path line
  exact Equiv.ofBijective source
    ⟨leftInverse.injective, M.surjective_cCollisionComponentSource path top bottom⟩

/-- Exact component count, strengthening the existing one-sided bound. -/
theorem card_cCollisionComponent_eq_skeleton_add_free
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.cCollisionLineGraph bottom).Component =
      Fintype.card (M.CSkeletonCluster path) + M.collisionFreeLines.card := by
  classical
  have count := (Fintype.card_congr
    (cCollisionComponentEquivSkeletonOrFree M path top bottom)).symm
  simpa only [Fintype.card_sum, Fintype.card_coe] using count

/-- The remaining circuit-rank discrepancy is exactly the bond/line
count, with the correct collision-free-line correction. This equality
does not assert that the discrepancy vanishes. -/
theorem circuitRank_difference_eq_bond_line_excess
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.cSkeletonBondMultigraph path).circuitRank -
        (M.cCollisionLineGraph bottom).circuitRank =
      (Fintype.card (M.CSkeletonBond path) : ℤ) + Fintype.card M.Line -
        2 * Fintype.card M.CAtom - M.collisionFreeLines.card := by
  classical
  simp only [FiniteUndirectedMultigraph.circuitRank,
    M.card_cSkeletonBondMultigraph_component path,
    card_cCollisionComponent_eq_skeleton_add_free M path top bottom, Nat.cast_add]
  ring

end

end Boltzmann.Molecule.ActualLayerClusterRankBudget
