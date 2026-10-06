module

public import Boltzmann.HardSphere.Definition57DisjointUnionExactCluster
public import Boltzmann.Molecule.DeletedClusterGraphComponents
public import Mathlib.Logic.Equiv.Sum

/-!
# Exact deleted-cluster forests under genuine disjoint union

The assembly in the proof of Proposition 5.16, equations (5.61)--(5.64)
(locked paper pp. 52--53), must remain in the exact Definition-5.7 class.
This file proves its binary forest-preservation step for the existing
`LabeledMolecule.disjointUnion` construction.

The auxiliary graph is not replaced by a simple graph or an assumed graph
isomorphism.  Its literal O-atom edges, edge-based deleted-cluster vertices,
and complete components have additive cardinalities, by actual carrier
equivalences.  Consequently its integral circuit rank is additive.  The
existing rank-zero characterization yields the original forest predicate,
including empty components, loops, and parallel O-atom identities.

No one-layer, exact-cluster bound, reconstruction, or operator-factorization
claim is made here.  Bounds compatibility and label disjointness below are
only the inputs required by the existing labeled union constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule
open Classical

noncomputable section

private theorem definition514_disjointUnion_oAtom_card
    (left right : RawIncidence) :
    Fintype.card (RawIncidence.disjointUnion left right).OAtom =
      Fintype.card left.OAtom + Fintype.card right.OAtom := by
  classical
  let predicate : left.Atom ⊕ right.Atom → Prop := fun atom =>
    match atom with
    | .inl source => left.atomKind source = .O
    | .inr source => right.atomKind source = .O
  let retained : {atom // predicate atom} ≃
      (RawIncidence.disjointUnion left right).OAtom :=
    (RawIncidence.disjointUnionAtomEquiv left right).subtypeEquiv
      (fun atom => by
        cases atom with
        | inl source =>
            change left.atomKind source = .O ↔
              (RawIncidence.disjointUnion left right).atomKind
                (RawIncidence.inlAtom left right source) = .O
            rw [RawIncidence.disjointUnion_atomKind_inl]
        | inr source =>
            change right.atomKind source = .O ↔
              (RawIncidence.disjointUnion left right).atomKind
                (RawIncidence.inrAtom left right source) = .O
            rw [RawIncidence.disjointUnion_atomKind_inr])
  let atoms : left.OAtom ⊕ right.OAtom ≃
      (RawIncidence.disjointUnion left right).OAtom :=
    (Equiv.subtypeSum (p := predicate)).symm.trans retained
  simpa only [Fintype.card_sum] using Fintype.card_congr atoms.symm

private theorem definition514_disjointUnion_deletedClusterGraph_circuitRank
    (left right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (rightPath : right.LinePathWellFormed)
    (leftBottom : left.AtomsHaveTwoBottomPorts)
    (rightBottom : right.AtomsHaveTwoBottomPorts) :
    @FiniteUndirectedMultigraph.circuitRank _ _
      (RawIncidence.deletedClusterFintype (RawIncidence.disjointUnion left right)) _
      ((RawIncidence.disjointUnion left right).deletedClusterGraph
        (RawIncidence.disjointUnion_atomsHaveTwoBottomPorts
          left right leftBottom rightBottom)) =
      @FiniteUndirectedMultigraph.circuitRank _ _ (RawIncidence.deletedClusterFintype left) _
        (left.deletedClusterGraph leftBottom) +
      @FiniteUndirectedMultigraph.circuitRank _ _ (RawIncidence.deletedClusterFintype right) _
        (right.deletedClusterGraph rightBottom) := by
  classical
  let union := RawIncidence.disjointUnion left right
  let unionBottom := RawIncidence.disjointUnion_atomsHaveTwoBottomPorts
    left right leftBottom rightBottom
  have edges := definition514_disjointUnion_oAtom_card left right
  have vertices := Fintype.card_congr
    (RawIncidence.disjointUnionDeletedClusterEquiv left right).symm
  rw [Fintype.card_sum] at vertices
  have completeComponents := Fintype.card_congr
    (RawIncidence.disjointUnionComponentEquiv left right).symm
  rw [Fintype.card_sum] at completeComponents
  have unionComponents := Fintype.card_congr
    (union.deletedClusterGraphComponentEquivMoleculeComponent
      (RawIncidence.disjointUnion_linePathWellFormed
        left right leftPath rightPath) unionBottom)
  have leftComponents := Fintype.card_congr
    (left.deletedClusterGraphComponentEquivMoleculeComponent
      leftPath leftBottom)
  have rightComponents := Fintype.card_congr
    (right.deletedClusterGraphComponentEquivMoleculeComponent
      rightPath rightBottom)
  simp only [Fintype.card_eq_nat_card] at *
  simp only [FiniteUndirectedMultigraph.circuitRank, Fintype.card_eq_nat_card]
  change (Nat.card union.OAtom : ℤ) - Nat.card union.DeletedCluster +
      Nat.card (@FiniteUndirectedMultigraph.Component _ _ union.deletedClusterFintype _
        (union.deletedClusterGraph unionBottom)) = _
  dsimp only [union, unionBottom] at *
  omega

/-- The actual labeled binary union preserves Definition 5.7's literal
deleted-cluster forest condition.  No graph equivalence, count identity,
or forest property of the target is supplied as a premise. -/
theorem definition57ExactClusterGraphIsForest_disjointUnion
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelsDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (leftForest : Definition57ExactClusterGraphIsForest left)
    (rightForest : Definition57ExactClusterGraphIsForest right) :
    Definition57ExactClusterGraphIsForest
      (LabeledMolecule.disjointUnion left right boundsEq labelsDisjoint) := by
  apply (FiniteUndirectedMultigraph.circuitRank_eq_zero_iff_isForest _).mp
  change @FiniteUndirectedMultigraph.circuitRank _ _
    (RawIncidence.deletedClusterFintype
      (RawIncidence.disjointUnion left.data.incidence right.data.incidence)) _
    ((RawIncidence.disjointUnion left.data.incidence right.data.incidence).deletedClusterGraph
        (RawIncidence.disjointUnion_atomsHaveTwoBottomPorts
          left.data.incidence right.data.incidence
          left.wellFormed.atomsHaveTwoBottomPorts
          right.wellFormed.atomsHaveTwoBottomPorts)) = 0
  rw [definition514_disjointUnion_deletedClusterGraph_circuitRank
    left.data.incidence right.data.incidence
    left.wellFormed.linePathWellFormed right.wellFormed.linePathWellFormed
    left.wellFormed.atomsHaveTwoBottomPorts
    right.wellFormed.atomsHaveTwoBottomPorts]
  simp only [(FiniteUndirectedMultigraph.circuitRank_eq_zero_iff_isForest
    (left.data.incidence.deletedClusterGraph
      left.wellFormed.atomsHaveTwoBottomPorts)).mpr leftForest,
    (FiniteUndirectedMultigraph.circuitRank_eq_zero_iff_isForest
      (right.data.incidence.deletedClusterGraph
        right.wellFormed.atomsHaveTwoBottomPorts)).mpr rightForest,
    add_zero]

end

end Boltzmann.HardSphere
