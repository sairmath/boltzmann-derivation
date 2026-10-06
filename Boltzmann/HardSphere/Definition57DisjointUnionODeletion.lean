module

public import Boltzmann.HardSphere.Definition57DisjointUnionExactCluster
public import Boltzmann.Molecule.ODeletionLineCoherentNormalForm

/-!
# Exact O-deletion transport through a genuine disjoint union

This module closes the first structural obstruction left by the exact-cluster disjoint-union development.
It starts from the literal one-step `ODeletion` certificate and transports
every local witness through the canonical finite-carrier disjoint union.
The intended target of a deletion in the left summand is the literal union of
the deletion target with the unchanged right summand; the symmetric
construction deletes in the right summand.

No deleted-cluster equivalence is used to manufacture surgery data.  In
particular, the deletion site, four removed edges, edge quotient, retained
carriers, endpoint carriers, initial links, layers, and maximal ov-segment
law must all be transported explicitly before an `AllODeletion` sequence can
be lifted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace OStrandAt

/-- Inject one oriented strand into the left summand of a raw disjoint
union. -/
def disjointUnionInl {left : RawIncidence} {atom : left.Atom}
    (strand : OStrandAt left atom) (right : RawIncidence) :
    OStrandAt (RawIncidence.disjointUnion left right)
      (RawIncidence.inlAtom left right atom) where
  lower := RawIncidence.inlEdge left right strand.lower
  upper := RawIncidence.inlEdge left right strand.upper
  serial := RawIncidence.disjointUnion_serialAt_inl left right strand.serial

/-- Inject one oriented strand into the right summand of a raw disjoint
union. -/
def disjointUnionInr (left : RawIncidence)
    {right : RawIncidence} {atom : right.Atom}
    (strand : OStrandAt right atom) :
    OStrandAt (RawIncidence.disjointUnion left right)
      (RawIncidence.inrAtom left right atom) where
  lower := RawIncidence.inrEdge left right strand.lower
  upper := RawIncidence.inrEdge left right strand.upper
  serial := RawIncidence.disjointUnion_serialAt_inr left right strand.serial

end OStrandAt

namespace ODeletionSite

/-- Inject an exact O-deletion site into the left summand.  The side-fiber
laws are reflected against arbitrary union edges, so this records that no
edge of the untouched summand is incident to the selected atom. -/
def disjointUnionInl {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) :
    ODeletionSite (RawIncidence.disjointUnion left right) where
  atom := RawIncidence.inlAtom left right site.atom
  isO := by
    rw [RawIncidence.disjointUnion_atomKind_inl]
    exact site.isO
  first := site.first.disjointUnionInl right
  second := site.second.disjointUnionInl right
  bottom_edges := by
    intro edge
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge =>
        (RawIncidence.disjointUnion left right).EdgeAtAtomOnSide
            (RawIncidence.inlAtom left right site.atom) .bottom edge ↔
          edge = RawIncidence.inlEdge left right site.first.lower ∨
          edge = RawIncidence.inlEdge left right site.second.lower)
    · intro sourceEdge
      rw [RawIncidence.disjointUnion_edgeAtAtomOnSide_inl_iff]
      simpa [OStrandAt.disjointUnionInl] using site.bottom_edges sourceEdge
    · intro sourceEdge
      constructor
      · intro h
        exact False.elim
          (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inl_inr
            left right site.atom .bottom sourceEdge h)
      · rintro (h | h)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              site.first.lower sourceEdge h.symm)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              site.second.lower sourceEdge h.symm)
  top_edges := by
    intro edge
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge =>
        (RawIncidence.disjointUnion left right).EdgeAtAtomOnSide
            (RawIncidence.inlAtom left right site.atom) .top edge ↔
          edge = RawIncidence.inlEdge left right site.first.upper ∨
          edge = RawIncidence.inlEdge left right site.second.upper)
    · intro sourceEdge
      rw [RawIncidence.disjointUnion_edgeAtAtomOnSide_inl_iff]
      simpa [OStrandAt.disjointUnionInl] using site.top_edges sourceEdge
    · intro sourceEdge
      constructor
      · intro h
        exact False.elim
          (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inl_inr
            left right site.atom .top sourceEdge h)
      · rintro (h | h)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              site.first.upper sourceEdge h.symm)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              site.second.upper sourceEdge h.symm)
  four_edges := by
    change
      ({RawIncidence.inlEdge left right site.first.lower,
        RawIncidence.inlEdge left right site.first.upper,
        RawIncidence.inlEdge left right site.second.lower,
        RawIncidence.inlEdge left right site.second.upper} :
          Finset (RawIncidence.disjointUnion left right).Edge).card = 4
    rw [show
      ({RawIncidence.inlEdge left right site.first.lower,
        RawIncidence.inlEdge left right site.first.upper,
        RawIncidence.inlEdge left right site.second.lower,
        RawIncidence.inlEdge left right site.second.upper} :
          Finset (RawIncidence.disjointUnion left right).Edge) =
        site.removedEdges.map (RawIncidence.inlEdge left right) by
          ext edge
          simp [ODeletionSite.removedEdges]]
    rw [Finset.card_map, site.card_removedEdges]
  distinct_lines := by
    intro h
    apply site.distinct_lines
    apply (RawIncidence.inlLine left right).injective
    change
      (RawIncidence.disjointUnion left right).lineOfEdge
          (RawIncidence.inlEdge left right site.first.lower) =
        (RawIncidence.disjointUnion left right).lineOfEdge
          (RawIncidence.inlEdge left right site.second.lower) at h
    rw [RawIncidence.disjointUnion_lineOfEdge_inl,
      RawIncidence.disjointUnion_lineOfEdge_inl] at h
    exact h

/-- Inject an exact O-deletion site into the right summand. -/
def disjointUnionInr (left : RawIncidence)
    {right : RawIncidence} (site : ODeletionSite right) :
    ODeletionSite (RawIncidence.disjointUnion left right) where
  atom := RawIncidence.inrAtom left right site.atom
  isO := by
    rw [RawIncidence.disjointUnion_atomKind_inr]
    exact site.isO
  first := site.first.disjointUnionInr left
  second := site.second.disjointUnionInr left
  bottom_edges := by
    intro edge
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge =>
        (RawIncidence.disjointUnion left right).EdgeAtAtomOnSide
            (RawIncidence.inrAtom left right site.atom) .bottom edge ↔
          edge = RawIncidence.inrEdge left right site.first.lower ∨
          edge = RawIncidence.inrEdge left right site.second.lower)
    · intro sourceEdge
      constructor
      · intro h
        exact False.elim
          (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inr_inl
            left right site.atom .bottom sourceEdge h)
      · rintro (h | h)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              sourceEdge site.first.lower h)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              sourceEdge site.second.lower h)
    · intro sourceEdge
      rw [RawIncidence.disjointUnion_edgeAtAtomOnSide_inr_iff]
      simpa [OStrandAt.disjointUnionInr] using site.bottom_edges sourceEdge
  top_edges := by
    intro edge
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge =>
        (RawIncidence.disjointUnion left right).EdgeAtAtomOnSide
            (RawIncidence.inrAtom left right site.atom) .top edge ↔
          edge = RawIncidence.inrEdge left right site.first.upper ∨
          edge = RawIncidence.inrEdge left right site.second.upper)
    · intro sourceEdge
      constructor
      · intro h
        exact False.elim
          (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inr_inl
            left right site.atom .top sourceEdge h)
      · rintro (h | h)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              sourceEdge site.first.upper h)
        · exact False.elim
            (RawIncidence.inlEdge_ne_inrEdge left right
              sourceEdge site.second.upper h)
    · intro sourceEdge
      rw [RawIncidence.disjointUnion_edgeAtAtomOnSide_inr_iff]
      simpa [OStrandAt.disjointUnionInr] using site.top_edges sourceEdge
  four_edges := by
    change
      ({RawIncidence.inrEdge left right site.first.lower,
        RawIncidence.inrEdge left right site.first.upper,
        RawIncidence.inrEdge left right site.second.lower,
        RawIncidence.inrEdge left right site.second.upper} :
          Finset (RawIncidence.disjointUnion left right).Edge).card = 4
    rw [show
      ({RawIncidence.inrEdge left right site.first.lower,
        RawIncidence.inrEdge left right site.first.upper,
        RawIncidence.inrEdge left right site.second.lower,
        RawIncidence.inrEdge left right site.second.upper} :
          Finset (RawIncidence.disjointUnion left right).Edge) =
        site.removedEdges.map (RawIncidence.inrEdge left right) by
          ext edge
          simp [ODeletionSite.removedEdges]]
    rw [Finset.card_map, site.card_removedEdges]
  distinct_lines := by
    intro h
    apply site.distinct_lines
    apply (RawIncidence.inrLine left right).injective
    change
      (RawIncidence.disjointUnion left right).lineOfEdge
          (RawIncidence.inrEdge left right site.first.lower) =
        (RawIncidence.disjointUnion left right).lineOfEdge
          (RawIncidence.inrEdge left right site.second.lower) at h
    rw [RawIncidence.disjointUnion_lineOfEdge_inr,
      RawIncidence.disjointUnion_lineOfEdge_inr] at h
    exact h

theorem disjointUnionInl_atom {left : RawIncidence}
    (site : ODeletionSite left) (right : RawIncidence) :
    (site.disjointUnionInl right).atom =
      RawIncidence.inlAtom left right site.atom :=
  rfl

end ODeletionSite

namespace RawIncidence

/-! ## Exact maximal-ov-segment coproduct laws -/

/-- Source-side maximal-ov-segment connectivity for two union edges. -/
def DisjointUnionSourceSameMaximalOvSegment (left right : RawIncidence)
    (first second : (disjointUnion left right).Edge) : Prop :=
  match (disjointUnionEdgeEquiv left right).symm first,
      (disjointUnionEdgeEquiv left right).symm second with
  | .inl sourceFirst, .inl sourceSecond =>
      left.SameMaximalOvSegment sourceFirst sourceSecond
  | .inr sourceFirst, .inr sourceSecond =>
      right.SameMaximalOvSegment sourceFirst sourceSecond
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

@[simp]
theorem disjointUnionSourceSameMaximalOvSegment_inl_inl
    (left right : RawIncidence) (first second : left.Edge) :
    DisjointUnionSourceSameMaximalOvSegment left right
        (inlEdge left right first) (inlEdge left right second) ↔
      left.SameMaximalOvSegment first second := by
  simp [DisjointUnionSourceSameMaximalOvSegment, inlEdge]

@[simp]
theorem disjointUnionSourceSameMaximalOvSegment_inr_inr
    (left right : RawIncidence) (first second : right.Edge) :
    DisjointUnionSourceSameMaximalOvSegment left right
        (inrEdge left right first) (inrEdge left right second) ↔
      right.SameMaximalOvSegment first second := by
  simp [DisjointUnionSourceSameMaximalOvSegment, inrEdge]

@[simp]
theorem not_disjointUnionSourceSameMaximalOvSegment_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ DisjointUnionSourceSameMaximalOvSegment left right
      (inlEdge left right first) (inrEdge left right second) := by
  simp [DisjointUnionSourceSameMaximalOvSegment, inlEdge, inrEdge]

@[simp]
theorem not_disjointUnionSourceSameMaximalOvSegment_inr_inl
    (left right : RawIncidence) (first : right.Edge) (second : left.Edge) :
    ¬ DisjointUnionSourceSameMaximalOvSegment left right
      (inrEdge left right first) (inlEdge left right second) := by
  simp [DisjointUnionSourceSameMaximalOvSegment, inlEdge, inrEdge]

/-- The source-side maximal-segment relation is reflexive. -/
theorem disjointUnionSourceSameMaximalOvSegment_refl
    (left right : RawIncidence)
    (edge : (disjointUnion left right).Edge) :
    DisjointUnionSourceSameMaximalOvSegment left right edge edge := by
  apply disjointUnion_edge_cases left right
    (fun edge =>
      DisjointUnionSourceSameMaximalOvSegment left right edge edge)
  · intro source
    exact (disjointUnionSourceSameMaximalOvSegment_inl_inl
      left right source source).mpr (left.sameMaximalOvSegment_refl source)
  · intro source
    exact (disjointUnionSourceSameMaximalOvSegment_inr_inr
      left right source source).mpr (right.sameMaximalOvSegment_refl source)

/-- The source-side maximal-segment relation is transitive. -/
theorem DisjointUnionSourceSameMaximalOvSegment.trans
    {left right : RawIncidence}
    {first second third : (disjointUnion left right).Edge}
    (hfirst : DisjointUnionSourceSameMaximalOvSegment
      left right first second)
    (hsecond : DisjointUnionSourceSameMaximalOvSegment
      left right second third) :
    DisjointUnionSourceSameMaximalOvSegment left right first third := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      DisjointUnionSourceSameMaximalOvSegment left right first second →
      DisjointUnionSourceSameMaximalOvSegment left right second third →
        DisjointUnionSourceSameMaximalOvSegment left right first third)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameMaximalOvSegment left right
            (inlEdge left right sourceFirst) second →
        DisjointUnionSourceSameMaximalOvSegment left right second third →
          DisjointUnionSourceSameMaximalOvSegment left right
            (inlEdge left right sourceFirst) third)
    · intro sourceSecond hleft
      apply disjointUnion_edge_cases left right
        (fun third =>
          DisjointUnionSourceSameMaximalOvSegment left right
              (inlEdge left right sourceSecond) third →
            DisjointUnionSourceSameMaximalOvSegment left right
              (inlEdge left right sourceFirst) third)
      · intro sourceThird hright
        exact (disjointUnionSourceSameMaximalOvSegment_inl_inl
          left right sourceFirst sourceThird).mpr
            (left.sameMaximalOvSegment_trans
              ((disjointUnionSourceSameMaximalOvSegment_inl_inl
                left right sourceFirst sourceSecond).mp hleft)
              ((disjointUnionSourceSameMaximalOvSegment_inl_inl
                left right sourceSecond sourceThird).mp hright))
      · intro _ hright
        exact False.elim
          (not_disjointUnionSourceSameMaximalOvSegment_inl_inr
            left right sourceSecond _ hright)
    · intro _ hleft _
      exact False.elim
        (not_disjointUnionSourceSameMaximalOvSegment_inl_inr
          left right sourceFirst _ hleft)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameMaximalOvSegment left right
            (inrEdge left right sourceFirst) second →
        DisjointUnionSourceSameMaximalOvSegment left right second third →
          DisjointUnionSourceSameMaximalOvSegment left right
            (inrEdge left right sourceFirst) third)
    · intro _ hleft _
      exact False.elim
        (not_disjointUnionSourceSameMaximalOvSegment_inr_inl
          left right sourceFirst _ hleft)
    · intro sourceSecond hleft
      apply disjointUnion_edge_cases left right
        (fun third =>
          DisjointUnionSourceSameMaximalOvSegment left right
              (inrEdge left right sourceSecond) third →
            DisjointUnionSourceSameMaximalOvSegment left right
              (inrEdge left right sourceFirst) third)
      · intro _ hright
        exact False.elim
          (not_disjointUnionSourceSameMaximalOvSegment_inr_inl
            left right sourceSecond _ hright)
      · intro sourceThird hright
        exact (disjointUnionSourceSameMaximalOvSegment_inr_inr
          left right sourceFirst sourceThird).mpr
            (right.sameMaximalOvSegment_trans
              ((disjointUnionSourceSameMaximalOvSegment_inr_inr
                left right sourceFirst sourceSecond).mp hleft)
              ((disjointUnionSourceSameMaximalOvSegment_inr_inr
                left right sourceSecond sourceThird).mp hright))
  · exact hfirst
  · exact hsecond

/-- Every union O-serial adjacency stays in one source summand. -/
theorem disjointUnionSourceSameMaximalOvSegment_of_adjacent
    (left right : RawIncidence)
    {first second : (disjointUnion left right).Edge}
    (hadjacent : (disjointUnion left right).OSerialAdjacent first second) :
    DisjointUnionSourceSameMaximalOvSegment left right first second := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      (disjointUnion left right).OSerialAdjacent first second →
        DisjointUnionSourceSameMaximalOvSegment left right first second)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        (disjointUnion left right).OSerialAdjacent
            (inlEdge left right sourceFirst) second →
          DisjointUnionSourceSameMaximalOvSegment left right
            (inlEdge left right sourceFirst) second)
    · intro sourceSecond h
      exact (disjointUnionSourceSameMaximalOvSegment_inl_inl
        left right sourceFirst sourceSecond).mpr
          (left.sameMaximalOvSegment_of_oSerialAdjacent
            ((disjointUnion_oSerialAdjacent_inl_iff
              left right sourceFirst sourceSecond).mp h))
    · intro sourceSecond h
      exact False.elim
        (not_disjointUnion_oSerialAdjacent_inl_inr
          left right sourceFirst sourceSecond h)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        (disjointUnion left right).OSerialAdjacent
            (inrEdge left right sourceFirst) second →
          DisjointUnionSourceSameMaximalOvSegment left right
            (inrEdge left right sourceFirst) second)
    · intro sourceSecond h
      exact False.elim
        (not_disjointUnion_oSerialAdjacent_inl_inr
          left right sourceSecond sourceFirst
          ((disjointUnion left right).oSerialAdjacent_symm h))
    · intro sourceSecond h
      exact (disjointUnionSourceSameMaximalOvSegment_inr_inr
        left right sourceFirst sourceSecond).mpr
          (right.sameMaximalOvSegment_of_oSerialAdjacent
            ((disjointUnion_oSerialAdjacent_inr_iff
              left right sourceFirst sourceSecond).mp h))
  · exact hadjacent

/-- A maximal-ov-segment path in the union never changes source summand. -/
theorem disjointUnionSourceSameMaximalOvSegment_of_same
    (left right : RawIncidence)
    {first second : (disjointUnion left right).Edge}
    (hsame : (disjointUnion left right).SameMaximalOvSegment first second) :
    DisjointUnionSourceSameMaximalOvSegment left right first second := by
  induction hsame with
  | refl =>
      exact disjointUnionSourceSameMaximalOvSegment_refl left right _
  | @tail middle last hprefix hstep ih =>
      exact ih.trans
        (disjointUnionSourceSameMaximalOvSegment_of_adjacent
          left right hstep)

/-- Left maximal-ov-segment connectivity is preserved by union injection. -/
theorem sameMaximalOvSegment_disjointUnion_inl
    (left right : RawIncidence) {first second : left.Edge}
    (hsame : left.SameMaximalOvSegment first second) :
    (disjointUnion left right).SameMaximalOvSegment
      (inlEdge left right first) (inlEdge left right second) := by
  induction hsame with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle last hprefix hstep ih =>
      exact ih.tail ((disjointUnion_oSerialAdjacent_inl_iff
        left right middle last).mpr hstep)

/-- Right maximal-ov-segment connectivity is preserved by union injection. -/
theorem sameMaximalOvSegment_disjointUnion_inr
    (left right : RawIncidence) {first second : right.Edge}
    (hsame : right.SameMaximalOvSegment first second) :
    (disjointUnion left right).SameMaximalOvSegment
      (inrEdge left right first) (inrEdge left right second) := by
  induction hsame with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle last hprefix hstep ih =>
      exact ih.tail ((disjointUnion_oSerialAdjacent_inr_iff
        left right middle last).mpr hstep)

/-- Maximal-ov-segment connectivity between left edges is exact. -/
@[simp]
theorem disjointUnion_sameMaximalOvSegment_inl_iff
    (left right : RawIncidence) (first second : left.Edge) :
    (disjointUnion left right).SameMaximalOvSegment
        (inlEdge left right first) (inlEdge left right second) ↔
      left.SameMaximalOvSegment first second := by
  constructor
  · intro h
    exact (disjointUnionSourceSameMaximalOvSegment_inl_inl
      left right first second).mp
        (disjointUnionSourceSameMaximalOvSegment_of_same left right h)
  · exact sameMaximalOvSegment_disjointUnion_inl left right

/-- Maximal-ov-segment connectivity between right edges is exact. -/
@[simp]
theorem disjointUnion_sameMaximalOvSegment_inr_iff
    (left right : RawIncidence) (first second : right.Edge) :
    (disjointUnion left right).SameMaximalOvSegment
        (inrEdge left right first) (inrEdge left right second) ↔
      right.SameMaximalOvSegment first second := by
  constructor
  · intro h
    exact (disjointUnionSourceSameMaximalOvSegment_inr_inr
      left right first second).mp
        (disjointUnionSourceSameMaximalOvSegment_of_same left right h)
  · exact sameMaximalOvSegment_disjointUnion_inr left right

/-- A maximal ov-segment never crosses the two summands. -/
theorem not_disjointUnion_sameMaximalOvSegment_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ (disjointUnion left right).SameMaximalOvSegment
      (inlEdge left right first) (inrEdge left right second) := by
  intro hsame
  exact not_disjointUnionSourceSameMaximalOvSegment_inl_inr
    left right first second
      (disjointUnionSourceSameMaximalOvSegment_of_same left right hsame)

end RawIncidence

/-! ## Retained atom carriers for a deletion in the left summand -/

/-- Recover the source summand of a retained atom at a left-injected
deletion site. -/
private def retainedODeletionAtomDisjointUnionInlSource
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence)
    (atom : RetainedODeletionAtom (site.disjointUnionInl right)) :
    RetainedODeletionAtom site ⊕ right.Atom :=
  match hsource :
      (RawIncidence.disjointUnionAtomEquiv left right).symm atom.1 with
  | .inl sourceAtom =>
      .inl ⟨sourceAtom, by
        intro hatom
        apply atom.2
        calc
          atom.1 = RawIncidence.disjointUnionAtomEquiv left right
              ((RawIncidence.disjointUnionAtomEquiv left right).symm atom.1) :=
            ((RawIncidence.disjointUnionAtomEquiv left right).apply_symm_apply
              atom.1).symm
          _ = RawIncidence.disjointUnionAtomEquiv left right
              (.inl sourceAtom) := congrArg _ hsource
          _ = RawIncidence.disjointUnionAtomEquiv left right
              (.inl site.atom) := congrArg _ (congrArg Sum.inl hatom)
          _ = (site.disjointUnionInl right).atom := rfl⟩
  | .inr sourceAtom => .inr sourceAtom

/-- Reinsert a classified retained atom into the raw union carrier. -/
private def retainedODeletionAtomDisjointUnionInlSourceInverse
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) :
    RetainedODeletionAtom site ⊕ right.Atom →
      RetainedODeletionAtom (site.disjointUnionInl right)
  | .inl atom =>
      ⟨RawIncidence.inlAtom left right atom.1, by
        intro heq
        apply atom.2
        exact (RawIncidence.inlAtom left right).injective heq⟩
  | .inr atom =>
      ⟨RawIncidence.inrAtom left right atom, by
        intro heq
        exact RawIncidence.inlAtom_ne_inrAtom left right site.atom atom
          heq.symm⟩

@[simp]
private theorem retainedODeletionAtomDisjointUnionInlSource_apply_inl
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) (atom : RetainedODeletionAtom site)
    (retained : RawIncidence.inlAtom left right atom.1 ≠
      (site.disjointUnionInl right).atom) :
    retainedODeletionAtomDisjointUnionInlSource site right
        ⟨RawIncidence.inlAtom left right atom.1, retained⟩ =
      .inl atom := by
  unfold retainedODeletionAtomDisjointUnionInlSource
  have hcanonical :
      (RawIncidence.disjointUnionAtomEquiv left right).symm
          (RawIncidence.inlAtom left right atom.1) = .inl atom.1 := by
    simp [RawIncidence.inlAtom]
  split
  next sourceAtom hsource =>
    apply congrArg Sum.inl
    apply Subtype.ext
    exact Sum.inl.inj (hsource.symm.trans hcanonical)
  next sourceAtom hsource =>
    have himpossible : Sum.inr sourceAtom = Sum.inl atom.1 :=
      hsource.symm.trans hcanonical
    contradiction

@[simp]
private theorem retainedODeletionAtomDisjointUnionInlSource_apply_inr
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) (atom : right.Atom)
    (retained : RawIncidence.inrAtom left right atom ≠
      (site.disjointUnionInl right).atom) :
    retainedODeletionAtomDisjointUnionInlSource site right
        ⟨RawIncidence.inrAtom left right atom, retained⟩ =
      .inr atom := by
  unfold retainedODeletionAtomDisjointUnionInlSource
  have hcanonical :
      (RawIncidence.disjointUnionAtomEquiv left right).symm
          (RawIncidence.inrAtom left right atom) = .inr atom := by
    simp [RawIncidence.inrAtom]
  split
  next sourceAtom hsource =>
    have himpossible : Sum.inl sourceAtom = Sum.inr atom :=
      hsource.symm.trans hcanonical
    contradiction
  next sourceAtom hsource =>
    exact congrArg Sum.inr (Sum.inr.inj (hsource.symm.trans hcanonical))

/-- A retained atom of a union after selecting a left deletion site is
exactly either a retained left atom or an arbitrary right atom. -/
private def retainedODeletionAtomDisjointUnionInlSourceEquiv
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) :
    RetainedODeletionAtom (site.disjointUnionInl right) ≃
      RetainedODeletionAtom site ⊕ right.Atom where
  toFun := retainedODeletionAtomDisjointUnionInlSource site right
  invFun := retainedODeletionAtomDisjointUnionInlSourceInverse site right
  left_inv atom := by
    unfold retainedODeletionAtomDisjointUnionInlSource
    split
    next sourceAtom hsource =>
      unfold retainedODeletionAtomDisjointUnionInlSourceInverse
      apply Subtype.ext
      exact (congrArg (RawIncidence.disjointUnionAtomEquiv left right)
        hsource).symm.trans
          ((RawIncidence.disjointUnionAtomEquiv left right).apply_symm_apply
            atom.1)
    next sourceAtom hsource =>
      unfold retainedODeletionAtomDisjointUnionInlSourceInverse
      apply Subtype.ext
      exact (congrArg (RawIncidence.disjointUnionAtomEquiv left right)
        hsource).symm.trans
          ((RawIncidence.disjointUnionAtomEquiv left right).apply_symm_apply
            atom.1)
  right_inv atom := by
    cases atom with
    | inl sourceAtom =>
        exact retainedODeletionAtomDisjointUnionInlSource_apply_inl
          site right sourceAtom _
    | inr sourceAtom =>
        exact retainedODeletionAtomDisjointUnionInlSource_apply_inr
          site right sourceAtom _

@[simp]
private theorem retainedODeletionAtomDisjointUnionInlSourceEquiv_apply_inl
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) (atom : RetainedODeletionAtom site)
    (retained : RawIncidence.inlAtom left right atom.1 ≠
      (site.disjointUnionInl right).atom) :
    retainedODeletionAtomDisjointUnionInlSourceEquiv site right
        ⟨RawIncidence.inlAtom left right atom.1, retained⟩ =
      .inl atom :=
  retainedODeletionAtomDisjointUnionInlSource_apply_inl
    site right atom retained

@[simp]
private theorem retainedODeletionAtomDisjointUnionInlSourceEquiv_apply_inr
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) (atom : right.Atom)
    (retained : RawIncidence.inrAtom left right atom ≠
      (site.disjointUnionInl right).atom) :
    retainedODeletionAtomDisjointUnionInlSourceEquiv site right
        ⟨RawIncidence.inrAtom left right atom, retained⟩ =
      .inr atom :=
  retainedODeletionAtomDisjointUnionInlSource_apply_inr
    site right atom retained

/-! ## A reusable exact subtype split for the raw edge coproduct -/

private def disjointUnionEdgeSubtypeSource
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge)
    (edge : {edge : (RawIncidence.disjointUnion left right).Edge //
      unionPredicate edge}) :
    {edge : left.Edge // leftPredicate edge} ⊕
      {edge : right.Edge // rightPredicate edge} :=
  match hsource :
      (RawIncidence.disjointUnionEdgeEquiv left right).symm edge.1 with
  | .inl sourceEdge =>
      .inl ⟨sourceEdge, (left_iff sourceEdge).mp (by
        have hinjected : RawIncidence.inlEdge left right sourceEdge = edge.1 :=
          (congrArg (RawIncidence.disjointUnionEdgeEquiv left right)
            hsource).symm.trans
              ((RawIncidence.disjointUnionEdgeEquiv left right).apply_symm_apply
                edge.1)
        rw [hinjected]
        exact edge.2)⟩
  | .inr sourceEdge =>
      .inr ⟨sourceEdge, (right_iff sourceEdge).mp (by
        have hinjected : RawIncidence.inrEdge left right sourceEdge = edge.1 :=
          (congrArg (RawIncidence.disjointUnionEdgeEquiv left right)
            hsource).symm.trans
              ((RawIncidence.disjointUnionEdgeEquiv left right).apply_symm_apply
                edge.1)
        rw [hinjected]
        exact edge.2)⟩

private def disjointUnionEdgeSubtypeSourceInverse
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge) :
    {edge : left.Edge // leftPredicate edge} ⊕
        {edge : right.Edge // rightPredicate edge} →
      {edge : (RawIncidence.disjointUnion left right).Edge //
        unionPredicate edge}
  | .inl edge =>
      ⟨RawIncidence.inlEdge left right edge.1,
        (left_iff edge.1).mpr edge.2⟩
  | .inr edge =>
      ⟨RawIncidence.inrEdge left right edge.1,
        (right_iff edge.1).mpr edge.2⟩

private theorem disjointUnionEdgeSubtypeSource_apply_inl
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge)
    (edge : {edge : left.Edge // leftPredicate edge}) :
    disjointUnionEdgeSubtypeSource left right unionPredicate
        leftPredicate rightPredicate left_iff right_iff
        ⟨RawIncidence.inlEdge left right edge.1,
          (left_iff edge.1).mpr edge.2⟩ =
      .inl edge := by
  unfold disjointUnionEdgeSubtypeSource
  have hcanonical :
      (RawIncidence.disjointUnionEdgeEquiv left right).symm
          (RawIncidence.inlEdge left right edge.1) = .inl edge.1 := by
    simp [RawIncidence.inlEdge]
  split
  next sourceEdge hsource =>
    apply congrArg Sum.inl
    apply Subtype.ext
    exact Sum.inl.inj (hsource.symm.trans hcanonical)
  next sourceEdge hsource =>
    have himpossible : Sum.inr sourceEdge = Sum.inl edge.1 :=
      hsource.symm.trans hcanonical
    contradiction

private theorem disjointUnionEdgeSubtypeSource_apply_inr
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge)
    (edge : {edge : right.Edge // rightPredicate edge}) :
    disjointUnionEdgeSubtypeSource left right unionPredicate
        leftPredicate rightPredicate left_iff right_iff
        ⟨RawIncidence.inrEdge left right edge.1,
          (right_iff edge.1).mpr edge.2⟩ =
      .inr edge := by
  unfold disjointUnionEdgeSubtypeSource
  have hcanonical :
      (RawIncidence.disjointUnionEdgeEquiv left right).symm
          (RawIncidence.inrEdge left right edge.1) = .inr edge.1 := by
    simp [RawIncidence.inrEdge]
  split
  next sourceEdge hsource =>
    have himpossible : Sum.inl sourceEdge = Sum.inr edge.1 :=
      hsource.symm.trans hcanonical
    contradiction
  next sourceEdge hsource =>
    apply congrArg Sum.inr
    apply Subtype.ext
    exact Sum.inr.inj (hsource.symm.trans hcanonical)

/-- Exact decomposition of any edge subtype whose predicate is componentwise
under the raw disjoint union. -/
private def disjointUnionEdgeSubtypeEquiv
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge) :
    {edge : (RawIncidence.disjointUnion left right).Edge //
        unionPredicate edge} ≃
      {edge : left.Edge // leftPredicate edge} ⊕
        {edge : right.Edge // rightPredicate edge} where
  toFun := disjointUnionEdgeSubtypeSource left right unionPredicate
    leftPredicate rightPredicate left_iff right_iff
  invFun := disjointUnionEdgeSubtypeSourceInverse left right unionPredicate
    leftPredicate rightPredicate left_iff right_iff
  left_inv edge := by
    unfold disjointUnionEdgeSubtypeSource
    split
    next sourceEdge hsource =>
      unfold disjointUnionEdgeSubtypeSourceInverse
      apply Subtype.ext
      exact (congrArg (RawIncidence.disjointUnionEdgeEquiv left right)
        hsource).symm.trans
          ((RawIncidence.disjointUnionEdgeEquiv left right).apply_symm_apply
            edge.1)
    next sourceEdge hsource =>
      unfold disjointUnionEdgeSubtypeSourceInverse
      apply Subtype.ext
      exact (congrArg (RawIncidence.disjointUnionEdgeEquiv left right)
        hsource).symm.trans
          ((RawIncidence.disjointUnionEdgeEquiv left right).apply_symm_apply
            edge.1)
  right_inv edge := by
    cases edge with
    | inl sourceEdge =>
        exact disjointUnionEdgeSubtypeSource_apply_inl left right
          unionPredicate leftPredicate rightPredicate left_iff right_iff
          sourceEdge
    | inr sourceEdge =>
        exact disjointUnionEdgeSubtypeSource_apply_inr left right
          unionPredicate leftPredicate rightPredicate left_iff right_iff
          sourceEdge

private theorem disjointUnionEdgeSubtypeEquiv_apply_inl
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge)
    (edge : {edge : left.Edge // leftPredicate edge}) :
    disjointUnionEdgeSubtypeEquiv left right unionPredicate
        leftPredicate rightPredicate left_iff right_iff
        ⟨RawIncidence.inlEdge left right edge.1,
          (left_iff edge.1).mpr edge.2⟩ = .inl edge :=
  disjointUnionEdgeSubtypeSource_apply_inl left right unionPredicate
    leftPredicate rightPredicate left_iff right_iff edge

private theorem disjointUnionEdgeSubtypeEquiv_apply_inr
    (left right : RawIncidence)
    (unionPredicate : (RawIncidence.disjointUnion left right).Edge → Prop)
    (leftPredicate : left.Edge → Prop)
    (rightPredicate : right.Edge → Prop)
    (left_iff : ∀ edge,
      unionPredicate (RawIncidence.inlEdge left right edge) ↔
        leftPredicate edge)
    (right_iff : ∀ edge,
      unionPredicate (RawIncidence.inrEdge left right edge) ↔
        rightPredicate edge)
    (edge : {edge : right.Edge // rightPredicate edge}) :
    disjointUnionEdgeSubtypeEquiv left right unionPredicate
        leftPredicate rightPredicate left_iff right_iff
        ⟨RawIncidence.inrEdge left right edge.1,
          (right_iff edge.1).mpr edge.2⟩ = .inr edge :=
  disjointUnionEdgeSubtypeSource_apply_inr left right unionPredicate
    leftPredicate rightPredicate left_iff right_iff edge

namespace ODeletionSite

@[simp]
theorem mem_disjointUnionInl_removedEdges_inl_iff
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) (edge : left.Edge) :
    RawIncidence.inlEdge left right edge ∈
        (site.disjointUnionInl right).removedEdges ↔
      edge ∈ site.removedEdges := by
  simp [ODeletionSite.removedEdges, ODeletionSite.disjointUnionInl,
    OStrandAt.disjointUnionInl, RawIncidence.inlEdge]

@[simp]
theorem not_mem_disjointUnionInl_removedEdges_inr
    {left : RawIncidence} (site : ODeletionSite left)
    (right : RawIncidence) (edge : right.Edge) :
    RawIncidence.inrEdge left right edge ∉
      (site.disjointUnionInl right).removedEdges := by
  simp [ODeletionSite.removedEdges, ODeletionSite.disjointUnionInl,
    OStrandAt.disjointUnionInl, RawIncidence.inlEdge,
    RawIncidence.inrEdge]

end ODeletionSite

namespace ODeletion

/-! ## Canonical edge, line, and link maps -/

/-- The edge quotient map applies the source deletion map on the left and
the identity on the untouched right summand. -/
def disjointUnionInlEdgeMap
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    (RawIncidence.disjointUnion source.incidence right.incidence).Edge →
      (RawIncidence.disjointUnion target.incidence right.incidence).Edge :=
  fun edge => RawIncidence.disjointUnionEdgeEquiv
    target.incidence right.incidence
      (Sum.map deletion.edgeMap id
        ((RawIncidence.disjointUnionEdgeEquiv source.incidence
          right.incidence).symm edge))

@[simp]
theorem disjointUnionInlEdgeMap_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : source.incidence.Edge) :
    deletion.disjointUnionInlEdgeMap right
        (RawIncidence.inlEdge source.incidence right.incidence edge) =
      RawIncidence.inlEdge target.incidence right.incidence
        (deletion.edgeMap edge) := by
  simp [disjointUnionInlEdgeMap, RawIncidence.inlEdge]

@[simp]
theorem disjointUnionInlEdgeMap_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : right.incidence.Edge) :
    deletion.disjointUnionInlEdgeMap right
        (RawIncidence.inrEdge source.incidence right.incidence edge) =
      RawIncidence.inrEdge target.incidence right.incidence edge := by
  simp [disjointUnionInlEdgeMap, RawIncidence.inrEdge]

/-- Particle lines are transported by the source deletion equivalence on the
left and kept literally on the right. -/
def disjointUnionInlLineEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    (RawIncidence.disjointUnion source.incidence right.incidence).Line ≃
      (RawIncidence.disjointUnion target.incidence right.incidence).Line :=
  (RawIncidence.disjointUnionLineEquiv source.incidence
      right.incidence).symm.trans
    ((Equiv.sumCongr deletion.lineEquiv (Equiv.refl _)).trans
      (RawIncidence.disjointUnionLineEquiv target.incidence right.incidence))

@[simp]
theorem disjointUnionInlLineEquiv_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (line : source.incidence.Line) :
    deletion.disjointUnionInlLineEquiv right
        (RawIncidence.inlLine source.incidence right.incidence line) =
      RawIncidence.inlLine target.incidence right.incidence
        (deletion.lineEquiv line) := by
  simp [disjointUnionInlLineEquiv, RawIncidence.inlLine]

@[simp]
theorem disjointUnionInlLineEquiv_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (line : right.incidence.Line) :
    deletion.disjointUnionInlLineEquiv right
        (RawIncidence.inrLine source.incidence right.incidence line) =
      RawIncidence.inrLine target.incidence right.incidence line := by
  simp [disjointUnionInlLineEquiv, RawIncidence.inrLine]

/-- Initial-link identities are transported componentwise. -/
def disjointUnionInlLinkEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    (RawIncidence.disjointUnion source.incidence right.incidence).Link ≃
      (RawIncidence.disjointUnion target.incidence right.incidence).Link :=
  (RawIncidence.disjointUnionLinkEquiv source.incidence
      right.incidence).symm.trans
    ((Equiv.sumCongr deletion.linkEquiv (Equiv.refl _)).trans
      (RawIncidence.disjointUnionLinkEquiv target.incidence right.incidence))

@[simp]
theorem disjointUnionInlLinkEquiv_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (link : source.incidence.Link) :
    deletion.disjointUnionInlLinkEquiv right
        (RawIncidence.inlLink source.incidence right.incidence link) =
      RawIncidence.inlLink target.incidence right.incidence
        (deletion.linkEquiv link) := by
  simp [disjointUnionInlLinkEquiv, RawIncidence.inlLink]

@[simp]
theorem disjointUnionInlLinkEquiv_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (link : right.incidence.Link) :
    deletion.disjointUnionInlLinkEquiv right
        (RawIncidence.inrLink source.incidence right.incidence link) =
      RawIncidence.inrLink target.incidence right.incidence link := by
  simp [disjointUnionInlLinkEquiv, RawIncidence.inrLink]

/-! ## Retained and old-target edge carriers -/

private theorem disjointUnionInlRetainedEdge_inl_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : source.incidence.Edge) :
    RawIncidence.inlEdge source.incidence right.incidence edge ∉
        (deletion.site.disjointUnionInl right.incidence).removedEdges ↔
      edge ∉ deletion.site.removedEdges :=
  not_congr
    (ODeletionSite.mem_disjointUnionInl_removedEdges_inl_iff
      deletion.site right.incidence edge)

private theorem disjointUnionInlRetainedEdge_inr_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : right.incidence.Edge) :
    RawIncidence.inrEdge source.incidence right.incidence edge ∉
        (deletion.site.disjointUnionInl right.incidence).removedEdges ↔
      True := by
  exact iff_true_intro
    (ODeletionSite.not_mem_disjointUnionInl_removedEdges_inr
      deletion.site right.incidence edge)

private def disjointUnionInlRetainedEdgeSourceEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    RetainedODeletionEdge
        (deletion.site.disjointUnionInl right.incidence) ≃
      RetainedODeletionEdge deletion.site ⊕ right.incidence.Edge :=
  (disjointUnionEdgeSubtypeEquiv source.incidence right.incidence
    (fun edge => edge ∉
      (deletion.site.disjointUnionInl right.incidence).removedEdges)
    (fun edge => edge ∉ deletion.site.removedEdges)
    (fun _ => True)
    (disjointUnionInlRetainedEdge_inl_iff deletion right)
    (disjointUnionInlRetainedEdge_inr_iff deletion right)).trans
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeUnivEquiv (fun _ => True.intro)))

private theorem disjointUnionInlRetainedEdgeSourceEquiv_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : RetainedODeletionEdge deletion.site)
    (retained : RawIncidence.inlEdge source.incidence right.incidence
      edge.1 ∉ (deletion.site.disjointUnionInl
        right.incidence).removedEdges) :
    disjointUnionInlRetainedEdgeSourceEquiv deletion right
        ⟨RawIncidence.inlEdge source.incidence right.incidence edge.1,
          retained⟩ = .inl edge := by
  simp only [disjointUnionInlRetainedEdgeSourceEquiv, Equiv.trans_apply]
  have hgeneric := disjointUnionEdgeSubtypeEquiv_apply_inl
    source.incidence right.incidence
    (fun unionEdge => unionEdge ∉
      (deletion.site.disjointUnionInl right.incidence).removedEdges)
    (fun sourceEdge => sourceEdge ∉ deletion.site.removedEdges)
    (fun _ => True)
    (disjointUnionInlRetainedEdge_inl_iff deletion right)
    (disjointUnionInlRetainedEdge_inr_iff deletion right) edge
  rw [show
    (⟨RawIncidence.inlEdge source.incidence right.incidence edge.1,
        retained⟩ : RetainedODeletionEdge
          (deletion.site.disjointUnionInl right.incidence)) =
      ⟨RawIncidence.inlEdge source.incidence right.incidence edge.1,
        (disjointUnionInlRetainedEdge_inl_iff deletion right edge.1).mpr
          edge.2⟩ by rfl]
  rw [hgeneric]
  rfl

private theorem disjointUnionInlRetainedEdgeSourceEquiv_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : right.incidence.Edge)
    (retained : RawIncidence.inrEdge source.incidence right.incidence edge ∉
      (deletion.site.disjointUnionInl right.incidence).removedEdges) :
    disjointUnionInlRetainedEdgeSourceEquiv deletion right
        ⟨RawIncidence.inrEdge source.incidence right.incidence edge,
          retained⟩ = .inr edge := by
  simp only [disjointUnionInlRetainedEdgeSourceEquiv, Equiv.trans_apply]
  have hgeneric := disjointUnionEdgeSubtypeEquiv_apply_inr
    source.incidence right.incidence
    (fun unionEdge => unionEdge ∉
      (deletion.site.disjointUnionInl right.incidence).removedEdges)
    (fun sourceEdge => sourceEdge ∉ deletion.site.removedEdges)
    (fun _ => True)
    (disjointUnionInlRetainedEdge_inl_iff deletion right)
    (disjointUnionInlRetainedEdge_inr_iff deletion right)
    (⟨edge, True.intro⟩ : {edge : right.incidence.Edge // True})
  rw [show
    (⟨RawIncidence.inrEdge source.incidence right.incidence edge,
        retained⟩ : RetainedODeletionEdge
          (deletion.site.disjointUnionInl right.incidence)) =
      ⟨RawIncidence.inrEdge source.incidence right.incidence edge,
        (disjointUnionInlRetainedEdge_inr_iff deletion right edge).mpr
          True.intro⟩ by rfl]
  rw [hgeneric]
  rfl

private theorem disjointUnionInlOldTargetEdge_inl_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : target.incidence.Edge) :
    (RawIncidence.inlEdge target.incidence right.incidence edge ≠
        RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement ∧
      RawIncidence.inlEdge target.incidence right.incidence edge ≠
        RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement) ↔
      (edge ≠ deletion.firstReplacement ∧
        edge ≠ deletion.secondReplacement) := by
  constructor
  · rintro ⟨hfirst, hsecond⟩
    exact ⟨fun heq => hfirst (congrArg
      (RawIncidence.inlEdge target.incidence right.incidence) heq),
      fun heq => hsecond (congrArg
        (RawIncidence.inlEdge target.incidence right.incidence) heq)⟩
  · rintro ⟨hfirst, hsecond⟩
    exact ⟨fun heq => hfirst ((RawIncidence.inlEdge target.incidence
      right.incidence).injective heq),
      fun heq => hsecond ((RawIncidence.inlEdge target.incidence
        right.incidence).injective heq)⟩

private theorem disjointUnionInlOldTargetEdge_inr_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : right.incidence.Edge) :
    (RawIncidence.inrEdge target.incidence right.incidence edge ≠
        RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement ∧
      RawIncidence.inrEdge target.incidence right.incidence edge ≠
        RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement) ↔ True := by
  constructor
  · intro _
    exact True.intro
  · intro _
    constructor
    · intro heq
      exact RawIncidence.inlEdge_ne_inrEdge target.incidence right.incidence
        deletion.firstReplacement edge heq.symm
    · intro heq
      exact RawIncidence.inlEdge_ne_inrEdge target.incidence right.incidence
        deletion.secondReplacement edge heq.symm

private def disjointUnionInlOldTargetEdgeSourceEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    OldTargetEdge
        (RawIncidence.disjointUnion target.incidence right.incidence)
        (RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement)
        (RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement) ≃
      OldTargetEdge target.incidence deletion.firstReplacement
          deletion.secondReplacement ⊕ right.incidence.Edge :=
  (disjointUnionEdgeSubtypeEquiv target.incidence right.incidence
    (fun edge =>
      edge ≠ RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement ∧
        edge ≠ RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement)
    (fun edge => edge ≠ deletion.firstReplacement ∧
      edge ≠ deletion.secondReplacement)
    (fun _ => True)
    (disjointUnionInlOldTargetEdge_inl_iff deletion right)
    (disjointUnionInlOldTargetEdge_inr_iff deletion right)).trans
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeUnivEquiv (fun _ => True.intro)))

private theorem disjointUnionInlOldTargetEdgeSourceEquiv_symm_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData)
    (edge : OldTargetEdge target.incidence deletion.firstReplacement
      deletion.secondReplacement) :
    (disjointUnionInlOldTargetEdgeSourceEquiv deletion right).symm
        (.inl edge) =
      ⟨RawIncidence.inlEdge target.incidence right.incidence edge.1,
        by
          exact (disjointUnionInlOldTargetEdge_inl_iff
            deletion right edge.1).mpr edge.2⟩ := by
  apply (disjointUnionInlOldTargetEdgeSourceEquiv deletion right).injective
  rw [(disjointUnionInlOldTargetEdgeSourceEquiv deletion right).apply_symm_apply]
  simp only [disjointUnionInlOldTargetEdgeSourceEquiv, Equiv.trans_apply]
  rw [disjointUnionEdgeSubtypeEquiv_apply_inl]
  rfl

private theorem disjointUnionInlOldTargetEdgeSourceEquiv_symm_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : right.incidence.Edge) :
    (disjointUnionInlOldTargetEdgeSourceEquiv deletion right).symm
        (.inr edge) =
      ⟨RawIncidence.inrEdge target.incidence right.incidence edge,
        by
          exact (disjointUnionInlOldTargetEdge_inr_iff
            deletion right edge).mpr True.intro⟩ := by
  apply (disjointUnionInlOldTargetEdgeSourceEquiv deletion right).injective
  rw [(disjointUnionInlOldTargetEdgeSourceEquiv deletion right).apply_symm_apply]
  simp only [disjointUnionInlOldTargetEdgeSourceEquiv, Equiv.trans_apply]
  have hgeneric := disjointUnionEdgeSubtypeEquiv_apply_inr
    target.incidence right.incidence
    (fun unionEdge =>
      unionEdge ≠ RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement ∧
        unionEdge ≠ RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement)
    (fun targetEdge => targetEdge ≠ deletion.firstReplacement ∧
      targetEdge ≠ deletion.secondReplacement)
    (fun _ => True)
    (disjointUnionInlOldTargetEdge_inl_iff deletion right)
    (disjointUnionInlOldTargetEdge_inr_iff deletion right)
    (⟨edge, True.intro⟩ : {edge : right.incidence.Edge // True})
  rw [show
    (⟨RawIncidence.inrEdge target.incidence right.incidence edge,
      (disjointUnionInlOldTargetEdge_inr_iff deletion right edge).mpr
        True.intro⟩ : OldTargetEdge
          (RawIncidence.disjointUnion target.incidence right.incidence)
          (RawIncidence.inlEdge target.incidence right.incidence
            deletion.firstReplacement)
          (RawIncidence.inlEdge target.incidence right.incidence
            deletion.secondReplacement)) =
      ⟨RawIncidence.inrEdge target.incidence right.incidence edge,
        (disjointUnionInlOldTargetEdge_inr_iff deletion right edge).mpr
          True.intro⟩ by rfl]
  rw [hgeneric]
  rfl

/-- Exact surviving-edge equivalence for a left deletion inside a disjoint
union. -/
def disjointUnionInlSurvivingEdgeEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    RetainedODeletionEdge
        (deletion.site.disjointUnionInl right.incidence) ≃
      OldTargetEdge
        (RawIncidence.disjointUnion target.incidence right.incidence)
        (RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement)
        (RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement) :=
  (disjointUnionInlRetainedEdgeSourceEquiv deletion right).trans
    ((Equiv.sumCongr deletion.survivingEdgeEquiv (Equiv.refl _)).trans
      (disjointUnionInlOldTargetEdgeSourceEquiv deletion right).symm)

@[simp]
theorem disjointUnionInlSurvivingEdgeEquiv_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : RetainedODeletionEdge deletion.site)
    (retained : RawIncidence.inlEdge source.incidence right.incidence
      edge.1 ∉ (deletion.site.disjointUnionInl
        right.incidence).removedEdges) :
    (deletion.disjointUnionInlSurvivingEdgeEquiv right
      ⟨RawIncidence.inlEdge source.incidence right.incidence edge.1,
        retained⟩).1 =
      RawIncidence.inlEdge target.incidence right.incidence
        (deletion.survivingEdgeEquiv edge).1 := by
  simp only [disjointUnionInlSurvivingEdgeEquiv, Equiv.trans_apply]
  rw [disjointUnionInlRetainedEdgeSourceEquiv_apply_inl]
  change ((disjointUnionInlOldTargetEdgeSourceEquiv deletion right).symm
    (.inl (deletion.survivingEdgeEquiv edge))).1 = _
  rw [disjointUnionInlOldTargetEdgeSourceEquiv_symm_apply_inl]

@[simp]
theorem disjointUnionInlSurvivingEdgeEquiv_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : right.incidence.Edge)
    (retained : RawIncidence.inrEdge source.incidence right.incidence edge ∉
      (deletion.site.disjointUnionInl right.incidence).removedEdges) :
    (deletion.disjointUnionInlSurvivingEdgeEquiv right
      ⟨RawIncidence.inrEdge source.incidence right.incidence edge,
        retained⟩).1 =
      RawIncidence.inrEdge target.incidence right.incidence edge := by
  simp only [disjointUnionInlSurvivingEdgeEquiv, Equiv.trans_apply]
  rw [disjointUnionInlRetainedEdgeSourceEquiv_apply_inr]
  change ((disjointUnionInlOldTargetEdgeSourceEquiv deletion right).symm
    (.inr edge)).1 = _
  rw [disjointUnionInlOldTargetEdgeSourceEquiv_symm_apply_inr]

/-- Exact retained-atom carrier for a deletion performed in the left
summand, followed by the canonical target-union naming. -/
def disjointUnionInlAtomEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    RetainedODeletionAtom
        (deletion.site.disjointUnionInl right.incidence) ≃
      (RawIncidence.disjointUnion target.incidence
        right.incidence).Atom :=
  (retainedODeletionAtomDisjointUnionInlSourceEquiv
      deletion.site right.incidence).trans
    ((Equiv.sumCongr deletion.atomEquiv (Equiv.refl _)).trans
      (RawIncidence.disjointUnionAtomEquiv target.incidence right.incidence))

@[simp]
theorem disjointUnionInlAtomEquiv_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (atom : RetainedODeletionAtom deletion.site) :
    deletion.disjointUnionInlAtomEquiv right
        ⟨RawIncidence.inlAtom source.incidence right.incidence atom.1,
          by
            intro h
            apply atom.2
            apply (RawIncidence.inlAtom source.incidence
              right.incidence).injective
            exact h⟩ =
      RawIncidence.inlAtom target.incidence right.incidence
        (deletion.atomEquiv atom) := by
  simp only [disjointUnionInlAtomEquiv, Equiv.trans_apply]
  rw [retainedODeletionAtomDisjointUnionInlSourceEquiv_apply_inl]
  rfl

@[simp]
theorem disjointUnionInlAtomEquiv_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (atom : right.incidence.Atom) :
    deletion.disjointUnionInlAtomEquiv right
        ⟨RawIncidence.inrAtom source.incidence right.incidence atom,
          by
            intro h
            exact RawIncidence.inlAtom_ne_inrAtom source.incidence
              right.incidence deletion.site.atom atom h.symm⟩ =
      RawIncidence.inrAtom target.incidence right.incidence atom := by
  simp only [disjointUnionInlAtomEquiv, Equiv.trans_apply]
  rw [retainedODeletionAtomDisjointUnionInlSourceEquiv_apply_inr]
  rfl

/-! ## Retained ports for a left deletion -/

private def disjointUnionInlRetainedPortSourceEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    RetainedODeletionPort
        (deletion.site.disjointUnionInl right.incidence) ≃
      RetainedODeletionPort deletion.site ⊕ right.incidence.Port :=
  ((Equiv.subtypeEquiv
      (p := fun port : (RawIncidence.disjointUnion source.incidence
          right.incidence).Port =>
        (RawIncidence.disjointUnion source.incidence
            right.incidence).portAtom port ≠
          (deletion.site.disjointUnionInl right.incidence).atom)
      (q := fun sourcePort : source.incidence.Port ⊕ right.incidence.Port =>
        match sourcePort with
        | .inl port => source.incidence.portAtom port ≠ deletion.site.atom
        | .inr _ => True)
      (RawIncidence.disjointUnionPortEquiv source.incidence
        right.incidence).symm (fun port => by
        obtain ⟨sourcePort, rfl⟩ :=
          (RawIncidence.disjointUnionPortEquiv source.incidence
            right.incidence).surjective port
        cases sourcePort with
        | inl sourcePort =>
            simp only [Equiv.symm_apply_apply]
            simp only [ODeletionSite.disjointUnionInl]
            exact (RawIncidence.inlAtom source.incidence
              right.incidence).injective.ne_iff
        | inr sourcePort =>
            simp only [Equiv.symm_apply_apply]
            simp only [ODeletionSite.disjointUnionInl]
            constructor
            · intro _
              exact True.intro
            · intro _ h
              exact RawIncidence.inlAtom_ne_inrAtom source.incidence
                right.incidence deletion.site.atom
                  (right.incidence.portAtom sourcePort) h.symm)).trans
    (Equiv.subtypeSum.trans
      (Equiv.sumCongr (Equiv.refl _)
        (Equiv.subtypeUnivEquiv (fun _ => True.intro)))))

/-- Exact retained-port equivalence for a deletion performed in the left
summand.  Remote right ports remain literally unchanged. -/
def disjointUnionInlPortEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    RetainedODeletionPort
        (deletion.site.disjointUnionInl right.incidence) ≃
      (RawIncidence.disjointUnion target.incidence
        right.incidence).Port :=
  (disjointUnionInlRetainedPortSourceEquiv deletion right).trans
    ((Equiv.sumCongr deletion.portEquiv (Equiv.refl _)).trans
      (RawIncidence.disjointUnionPortEquiv target.incidence right.incidence))

@[simp]
theorem disjointUnionInlPortEquiv_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (port : RetainedODeletionPort deletion.site) :
    deletion.disjointUnionInlPortEquiv right
        ⟨RawIncidence.inlPort source.incidence right.incidence port.1,
          by
            rw [RawIncidence.disjointUnion_portAtom_inl]
            intro h
            exact port.2 ((RawIncidence.inlAtom source.incidence
              right.incidence).injective h)⟩ =
      RawIncidence.inlPort target.incidence right.incidence
        (deletion.portEquiv port) := by
  simp [disjointUnionInlPortEquiv,
    disjointUnionInlRetainedPortSourceEquiv, RawIncidence.inlPort,
    Equiv.subtypeSum]

@[simp]
theorem disjointUnionInlPortEquiv_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (port : right.incidence.Port) :
    deletion.disjointUnionInlPortEquiv right
        ⟨RawIncidence.inrPort source.incidence right.incidence port,
          by
            rw [RawIncidence.disjointUnion_portAtom_inr]
            intro h
            exact RawIncidence.inlAtom_ne_inrAtom source.incidence
              right.incidence deletion.site.atom
                (right.incidence.portAtom port) h.symm⟩ =
      RawIncidence.inrPort target.incidence right.incidence port := by
  simp [disjointUnionInlPortEquiv,
    disjointUnionInlRetainedPortSourceEquiv, RawIncidence.inrPort,
    Equiv.subtypeSum]

/-! ## Boundary-end carriers -/

/-- Exact coproduct decomposition of bottom-end edges. -/
private def disjointUnionBottomEndSourceEquiv (left right : RawIncidence) :
    (RawIncidence.disjointUnion left right).BottomEnd ≃
      left.BottomEnd ⊕ right.BottomEnd :=
  disjointUnionEdgeSubtypeEquiv left right
    (RawIncidence.disjointUnion left right).IsBottomEnd
    left.IsBottomEnd right.IsBottomEnd
    (RawIncidence.disjointUnion_isBottomEnd_inl_iff left right)
    (RawIncidence.disjointUnion_isBottomEnd_inr_iff left right)

@[simp]
private theorem disjointUnionBottomEndSourceEquiv_apply_inl
    (left right : RawIncidence) (endEdge : left.BottomEnd) :
    disjointUnionBottomEndSourceEquiv left right
        (RawIncidence.inlBottomEnd left right endEdge) =
      .inl endEdge :=
  disjointUnionEdgeSubtypeEquiv_apply_inl left right
    (RawIncidence.disjointUnion left right).IsBottomEnd
    left.IsBottomEnd right.IsBottomEnd
    (RawIncidence.disjointUnion_isBottomEnd_inl_iff left right)
    (RawIncidence.disjointUnion_isBottomEnd_inr_iff left right)
    endEdge

@[simp]
private theorem disjointUnionBottomEndSourceEquiv_apply_inr
    (left right : RawIncidence) (endEdge : right.BottomEnd) :
    disjointUnionBottomEndSourceEquiv left right
        (RawIncidence.inrBottomEnd left right endEdge) =
      .inr endEdge :=
  disjointUnionEdgeSubtypeEquiv_apply_inr left right
    (RawIncidence.disjointUnion left right).IsBottomEnd
    left.IsBottomEnd right.IsBottomEnd
    (RawIncidence.disjointUnion_isBottomEnd_inl_iff left right)
    (RawIncidence.disjointUnion_isBottomEnd_inr_iff left right)
    endEdge

@[simp]
private theorem disjointUnionBottomEndSourceEquiv_symm_apply_inl
    (left right : RawIncidence) (endEdge : left.BottomEnd) :
    (disjointUnionBottomEndSourceEquiv left right).symm (.inl endEdge) =
      RawIncidence.inlBottomEnd left right endEdge := by
  apply (disjointUnionBottomEndSourceEquiv left right).injective
  rw [(disjointUnionBottomEndSourceEquiv left right).apply_symm_apply]
  exact (disjointUnionBottomEndSourceEquiv_apply_inl left right endEdge).symm

@[simp]
private theorem disjointUnionBottomEndSourceEquiv_symm_apply_inr
    (left right : RawIncidence) (endEdge : right.BottomEnd) :
    (disjointUnionBottomEndSourceEquiv left right).symm (.inr endEdge) =
      RawIncidence.inrBottomEnd left right endEdge := by
  apply (disjointUnionBottomEndSourceEquiv left right).injective
  rw [(disjointUnionBottomEndSourceEquiv left right).apply_symm_apply]
  exact (disjointUnionBottomEndSourceEquiv_apply_inr left right endEdge).symm

/-- Exact coproduct decomposition of top-end edges. -/
private def disjointUnionTopEndSourceEquiv (left right : RawIncidence) :
    (RawIncidence.disjointUnion left right).TopEnd ≃
      left.TopEnd ⊕ right.TopEnd :=
  disjointUnionEdgeSubtypeEquiv left right
    (RawIncidence.disjointUnion left right).IsTopEnd
    left.IsTopEnd right.IsTopEnd
    (RawIncidence.disjointUnion_isTopEnd_inl_iff left right)
    (RawIncidence.disjointUnion_isTopEnd_inr_iff left right)

@[simp]
private theorem disjointUnionTopEndSourceEquiv_apply_inl
    (left right : RawIncidence) (endEdge : left.TopEnd) :
    disjointUnionTopEndSourceEquiv left right
        (RawIncidence.inlTopEnd left right endEdge) =
      .inl endEdge :=
  disjointUnionEdgeSubtypeEquiv_apply_inl left right
    (RawIncidence.disjointUnion left right).IsTopEnd
    left.IsTopEnd right.IsTopEnd
    (RawIncidence.disjointUnion_isTopEnd_inl_iff left right)
    (RawIncidence.disjointUnion_isTopEnd_inr_iff left right)
    endEdge

@[simp]
private theorem disjointUnionTopEndSourceEquiv_apply_inr
    (left right : RawIncidence) (endEdge : right.TopEnd) :
    disjointUnionTopEndSourceEquiv left right
        (RawIncidence.inrTopEnd left right endEdge) =
      .inr endEdge :=
  disjointUnionEdgeSubtypeEquiv_apply_inr left right
    (RawIncidence.disjointUnion left right).IsTopEnd
    left.IsTopEnd right.IsTopEnd
    (RawIncidence.disjointUnion_isTopEnd_inl_iff left right)
    (RawIncidence.disjointUnion_isTopEnd_inr_iff left right)
    endEdge

@[simp]
private theorem disjointUnionTopEndSourceEquiv_symm_apply_inl
    (left right : RawIncidence) (endEdge : left.TopEnd) :
    (disjointUnionTopEndSourceEquiv left right).symm (.inl endEdge) =
      RawIncidence.inlTopEnd left right endEdge := by
  apply (disjointUnionTopEndSourceEquiv left right).injective
  rw [(disjointUnionTopEndSourceEquiv left right).apply_symm_apply]
  exact (disjointUnionTopEndSourceEquiv_apply_inl left right endEdge).symm

@[simp]
private theorem disjointUnionTopEndSourceEquiv_symm_apply_inr
    (left right : RawIncidence) (endEdge : right.TopEnd) :
    (disjointUnionTopEndSourceEquiv left right).symm (.inr endEdge) =
      RawIncidence.inrTopEnd left right endEdge := by
  apply (disjointUnionTopEndSourceEquiv left right).injective
  rw [(disjointUnionTopEndSourceEquiv left right).apply_symm_apply]
  exact (disjointUnionTopEndSourceEquiv_apply_inr left right endEdge).symm

/-- Boundary-bottom identities are transported by the deletion on the left
and literally on the untouched right summand. -/
def disjointUnionInlBottomEndEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    (RawIncidence.disjointUnion source.incidence
        right.incidence).BottomEnd ≃
      (RawIncidence.disjointUnion target.incidence
        right.incidence).BottomEnd :=
  (disjointUnionBottomEndSourceEquiv source.incidence
      right.incidence).trans
    ((Equiv.sumCongr deletion.bottomEndEquiv (Equiv.refl _)).trans
      (disjointUnionBottomEndSourceEquiv target.incidence
        right.incidence).symm)

@[simp]
theorem disjointUnionInlBottomEndEquiv_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (endEdge : source.incidence.BottomEnd) :
    deletion.disjointUnionInlBottomEndEquiv right
        (RawIncidence.inlBottomEnd source.incidence right.incidence endEdge) =
      RawIncidence.inlBottomEnd target.incidence right.incidence
        (deletion.bottomEndEquiv endEdge) := by
  simp [disjointUnionInlBottomEndEquiv]

@[simp]
theorem disjointUnionInlBottomEndEquiv_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (endEdge : right.incidence.BottomEnd) :
    deletion.disjointUnionInlBottomEndEquiv right
        (RawIncidence.inrBottomEnd source.incidence right.incidence endEdge) =
      RawIncidence.inrBottomEnd target.incidence right.incidence endEdge := by
  simp [disjointUnionInlBottomEndEquiv]

/-- Boundary-top identities are transported by the deletion on the left and
literally on the untouched right summand. -/
def disjointUnionInlTopEndEquiv
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) :
    (RawIncidence.disjointUnion source.incidence
        right.incidence).TopEnd ≃
      (RawIncidence.disjointUnion target.incidence
        right.incidence).TopEnd :=
  (disjointUnionTopEndSourceEquiv source.incidence
      right.incidence).trans
    ((Equiv.sumCongr deletion.topEndEquiv (Equiv.refl _)).trans
      (disjointUnionTopEndSourceEquiv target.incidence
        right.incidence).symm)

@[simp]
theorem disjointUnionInlTopEndEquiv_apply_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (endEdge : source.incidence.TopEnd) :
    deletion.disjointUnionInlTopEndEquiv right
        (RawIncidence.inlTopEnd source.incidence right.incidence endEdge) =
      RawIncidence.inlTopEnd target.incidence right.incidence
        (deletion.topEndEquiv endEdge) := by
  simp [disjointUnionInlTopEndEquiv]

@[simp]
theorem disjointUnionInlTopEndEquiv_apply_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (endEdge : right.incidence.TopEnd) :
    deletion.disjointUnionInlTopEndEquiv right
        (RawIncidence.inrTopEnd source.incidence right.incidence endEdge) =
      RawIncidence.inrTopEnd target.incidence right.incidence endEdge := by
  simp [disjointUnionInlTopEndEquiv]

/-! ## The complete one-step lift -/

/-- The target summand has the same bounds as the fixed right summand after
one deletion in the left summand. -/
private theorem disjointUnionInlTargetBoundsEq
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData)
    (bounds_eq : source.layers.bounds = right.layers.bounds) :
    target.layers.bounds = right.layers.bounds :=
  deletion.bounds_eq.symm.trans bounds_eq

private theorem disjointUnionInlSurvivingEdgeEquiv_apply_inl_any
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (edge : source.incidence.Edge)
    (retained : RawIncidence.inlEdge source.incidence right.incidence edge ∉
      (deletion.site.disjointUnionInl right.incidence).removedEdges) :
    (deletion.disjointUnionInlSurvivingEdgeEquiv right
      ⟨RawIncidence.inlEdge source.incidence right.incidence edge,
        retained⟩).1 =
      RawIncidence.inlEdge target.incidence right.incidence
        (deletion.survivingEdgeEquiv
          ⟨edge, (ODeletionSite.mem_disjointUnionInl_removedEdges_inl_iff
            deletion.site right.incidence edge).not.mp retained⟩).1 := by
  simpa only [] using disjointUnionInlSurvivingEdgeEquiv_apply_inl
    deletion right
      (⟨edge, (ODeletionSite.mem_disjointUnionInl_removedEdges_inl_iff
        deletion.site right.incidence edge).not.mp retained⟩ :
          RetainedODeletionEdge deletion.site)
      retained

private theorem disjointUnionInlAtomEquiv_apply_inl_any
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (atom : source.incidence.Atom)
    (retained : RawIncidence.inlAtom source.incidence right.incidence atom ≠
      (deletion.site.disjointUnionInl right.incidence).atom) :
    deletion.disjointUnionInlAtomEquiv right
        ⟨RawIncidence.inlAtom source.incidence right.incidence atom,
          retained⟩ =
      RawIncidence.inlAtom target.incidence right.incidence
        (deletion.atomEquiv ⟨atom, fun h => retained (congrArg
          (RawIncidence.inlAtom source.incidence right.incidence) h)⟩) := by
  simpa only [] using disjointUnionInlAtomEquiv_apply_inl deletion right
    (⟨atom, fun h => retained (congrArg
      (RawIncidence.inlAtom source.incidence right.incidence) h)⟩ :
        RetainedODeletionAtom deletion.site)

private theorem disjointUnionInlAtomEquiv_apply_inr_any
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (atom : right.incidence.Atom)
    (retained : RawIncidence.inrAtom source.incidence right.incidence atom ≠
      (deletion.site.disjointUnionInl right.incidence).atom) :
    deletion.disjointUnionInlAtomEquiv right
        ⟨RawIncidence.inrAtom source.incidence right.incidence atom,
          retained⟩ =
      RawIncidence.inrAtom target.incidence right.incidence atom := by
  simpa only [] using disjointUnionInlAtomEquiv_apply_inr
    deletion right atom

private theorem disjointUnionInlPortEquiv_apply_inl_any
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (port : source.incidence.Port)
    (retained :
      (RawIncidence.disjointUnion source.incidence right.incidence).portAtom
          (RawIncidence.inlPort source.incidence right.incidence port) ≠
        (deletion.site.disjointUnionInl right.incidence).atom) :
    deletion.disjointUnionInlPortEquiv right
        ⟨RawIncidence.inlPort source.incidence right.incidence port,
          retained⟩ =
      RawIncidence.inlPort target.incidence right.incidence
        (deletion.portEquiv ⟨port, fun h => retained (by
          rw [RawIncidence.disjointUnion_portAtom_inl]
          exact congrArg
            (RawIncidence.inlAtom source.incidence right.incidence) h)⟩) := by
  simpa only [] using disjointUnionInlPortEquiv_apply_inl deletion right
    (⟨port, fun h => retained (by
      rw [RawIncidence.disjointUnion_portAtom_inl]
      exact congrArg
        (RawIncidence.inlAtom source.incidence right.incidence) h)⟩ :
      RetainedODeletionPort deletion.site)

private theorem disjointUnionInlPortEquiv_apply_inr_any
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (port : right.incidence.Port)
    (retained :
      (RawIncidence.disjointUnion source.incidence right.incidence).portAtom
          (RawIncidence.inrPort source.incidence right.incidence port) ≠
        (deletion.site.disjointUnionInl right.incidence).atom) :
    deletion.disjointUnionInlPortEquiv right
        ⟨RawIncidence.inrPort source.incidence right.incidence port,
          retained⟩ =
      RawIncidence.inrPort target.incidence right.incidence port := by
  simpa only [] using disjointUnionInlPortEquiv_apply_inr
    deletion right port

/-- A certified one-step O-deletion in the left summand lifts to the literal
finite-carrier disjoint union with any compatible well-formed right summand.
Every field of `ODeletion` is transported componentwise; this is not an
existence shortcut through a cluster equivalence. -/
def disjointUnionInl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (right : MoleculeData) (rightWellFormed : right.WellFormed)
    (bounds_eq : source.layers.bounds = right.layers.bounds) :
    ODeletion
      (MoleculeData.disjointUnionData source right bounds_eq)
      (MoleculeData.disjointUnionData target right
        (disjointUnionInlTargetBoundsEq deletion right bounds_eq)) where
  sourceWellFormed := MoleculeData.disjointUnionData_wellFormed
    source right bounds_eq deletion.sourceWellFormed rightWellFormed
  targetWellFormed := MoleculeData.disjointUnionData_wellFormed
    target right (disjointUnionInlTargetBoundsEq deletion right bounds_eq)
      deletion.targetWellFormed rightWellFormed
  site := deletion.site.disjointUnionInl right.incidence
  firstReplacement := RawIncidence.inlEdge target.incidence right.incidence
    deletion.firstReplacement
  secondReplacement := RawIncidence.inlEdge target.incidence right.incidence
    deletion.secondReplacement
  replacements_ne := fun h => deletion.replacements_ne
    ((RawIncidence.inlEdge target.incidence right.incidence).injective h)
  edgeMap := deletion.disjointUnionInlEdgeMap right
  edgeMap_first_lower := by
    simp [ODeletionSite.disjointUnionInl, OStrandAt.disjointUnionInl,
      deletion.edgeMap_first_lower]
  edgeMap_first_upper := by
    simp [ODeletionSite.disjointUnionInl, OStrandAt.disjointUnionInl,
      deletion.edgeMap_first_upper]
  edgeMap_second_lower := by
    simp [ODeletionSite.disjointUnionInl, OStrandAt.disjointUnionInl,
      deletion.edgeMap_second_lower]
  edgeMap_second_upper := by
    simp [ODeletionSite.disjointUnionInl, OStrandAt.disjointUnionInl,
      deletion.edgeMap_second_upper]
  edgeMap_surjective := by
    intro targetEdge
    apply RawIncidence.disjointUnion_edge_cases target.incidence
      right.incidence
      (fun edge => ∃ sourceEdge,
        deletion.disjointUnionInlEdgeMap right sourceEdge = edge)
    · intro edge
      rcases deletion.edgeMap_surjective edge with ⟨sourceEdge, hsource⟩
      exact ⟨RawIncidence.inlEdge source.incidence right.incidence sourceEdge,
        by rw [disjointUnionInlEdgeMap_inl, hsource]⟩
    · intro edge
      exact ⟨RawIncidence.inrEdge source.incidence right.incidence edge,
        disjointUnionInlEdgeMap_inr deletion right edge⟩
  edgeMap_eq_iff := by
    intro first second
    apply RawIncidence.disjointUnion_edge_cases source.incidence
      right.incidence
      (fun first => ∀ second,
        deletion.disjointUnionInlEdgeMap right first =
            deletion.disjointUnionInlEdgeMap right second ↔
          first = second ∨
            (first ∈ (deletion.site.disjointUnionInl
                right.incidence).first.edges ∧
              second ∈ (deletion.site.disjointUnionInl
                right.incidence).first.edges) ∨
            (first ∈ (deletion.site.disjointUnionInl
                right.incidence).second.edges ∧
              second ∈ (deletion.site.disjointUnionInl
                right.incidence).second.edges))
    · intro firstSource second
      obtain ⟨secondSource, rfl⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv source.incidence
          right.incidence).surjective second
      cases secondSource with
      | inl secondSource =>
        simp [RawIncidence.inlEdge,
          disjointUnionInlEdgeMap, ODeletionSite.disjointUnionInl,
          OStrandAt.disjointUnionInl, OStrandAt.edges,
          deletion.edgeMap_eq_iff]
      | inr secondSource =>
        simp [RawIncidence.inlEdge,
          disjointUnionInlEdgeMap, ODeletionSite.disjointUnionInl,
          OStrandAt.disjointUnionInl, OStrandAt.edges]
    · intro firstSource second
      obtain ⟨secondSource, rfl⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv source.incidence
          right.incidence).surjective second
      cases secondSource with
      | inl secondSource =>
        simp [RawIncidence.inlEdge, RawIncidence.inrEdge,
          disjointUnionInlEdgeMap, ODeletionSite.disjointUnionInl,
          OStrandAt.disjointUnionInl, OStrandAt.edges]
      | inr secondSource =>
        simp [RawIncidence.inlEdge, RawIncidence.inrEdge,
          disjointUnionInlEdgeMap, ODeletionSite.disjointUnionInl,
          OStrandAt.disjointUnionInl, OStrandAt.edges]
  atomEquiv := deletion.disjointUnionInlAtomEquiv right
  survivingEdgeEquiv := deletion.disjointUnionInlSurvivingEdgeEquiv right
  survivingEdgeEquiv_coe := by
    rintro ⟨edge, retained⟩
    refine (RawIncidence.disjointUnion_edge_cases source.incidence
      right.incidence
      (fun edge => ∀ retained : edge ∉
          (deletion.site.disjointUnionInl right.incidence).removedEdges,
        (deletion.disjointUnionInlSurvivingEdgeEquiv right
          ⟨edge, retained⟩).1 =
            deletion.disjointUnionInlEdgeMap right edge) ?_ ?_ edge) retained
    · intro sourceEdge retained
      have sourceRetained : sourceEdge ∉ deletion.site.removedEdges := by
        intro h
        exact retained ((ODeletionSite.mem_disjointUnionInl_removedEdges_inl_iff
          deletion.site right.incidence sourceEdge).mpr h)
      rw [disjointUnionInlSurvivingEdgeEquiv_apply_inl_any
          deletion right sourceEdge retained,
        disjointUnionInlEdgeMap_inl, deletion.survivingEdgeEquiv_coe]
    · intro sourceEdge retained
      rw [disjointUnionInlSurvivingEdgeEquiv_apply_inr
          deletion right sourceEdge retained,
        disjointUnionInlEdgeMap_inr]
  portEquiv := deletion.disjointUnionInlPortEquiv right
  lineEquiv := deletion.disjointUnionInlLineEquiv right
  linkEquiv := deletion.disjointUnionInlLinkEquiv right
  atomKind_map := by
    rintro ⟨atom, retained⟩
    refine (RawIncidence.disjointUnion_atom_cases source.incidence
      right.incidence
      (fun atom => ∀ retained : atom ≠
          (deletion.site.disjointUnionInl right.incidence).atom,
        (RawIncidence.disjointUnion target.incidence
            right.incidence).atomKind
              (deletion.disjointUnionInlAtomEquiv right ⟨atom, retained⟩) =
          (RawIncidence.disjointUnion source.incidence
            right.incidence).atomKind atom) ?_ ?_ atom) retained
    · intro sourceAtom retained
      have sourceRetained : sourceAtom ≠ deletion.site.atom := by
        intro h
        exact retained (congrArg
          (RawIncidence.inlAtom source.incidence right.incidence) h)
      rw [disjointUnionInlAtomEquiv_apply_inl_any
          deletion right sourceAtom retained,
        RawIncidence.disjointUnion_atomKind_inl,
        RawIncidence.disjointUnion_atomKind_inl]
      exact deletion.atomKind_map ⟨sourceAtom, sourceRetained⟩
    · intro sourceAtom retained
      rw [disjointUnionInlAtomEquiv_apply_inr_any
          deletion right sourceAtom retained,
        RawIncidence.disjointUnion_atomKind_inr,
        RawIncidence.disjointUnion_atomKind_inr]
  survivingEdgeForm_map := by
    rintro ⟨edge, retained⟩
    refine (RawIncidence.disjointUnion_edge_cases source.incidence
      right.incidence
      (fun edge => ∀ retained : edge ∉
          (deletion.site.disjointUnionInl right.incidence).removedEdges,
        (RawIncidence.disjointUnion target.incidence right.incidence).edgeForm
            (deletion.disjointUnionInlEdgeMap right edge) =
          (RawIncidence.disjointUnion source.incidence right.incidence).edgeForm
            edge) ?_ ?_ edge) retained
    · intro sourceEdge retained
      have sourceRetained : sourceEdge ∉ deletion.site.removedEdges := by
        intro h
        exact retained ((ODeletionSite.mem_disjointUnionInl_removedEdges_inl_iff
          deletion.site right.incidence sourceEdge).mpr h)
      rw [disjointUnionInlEdgeMap_inl,
        RawIncidence.disjointUnion_edgeForm_inl,
        RawIncidence.disjointUnion_edgeForm_inl]
      exact deletion.survivingEdgeForm_map ⟨sourceEdge, sourceRetained⟩
    · intro sourceEdge _
      rw [disjointUnionInlEdgeMap_inr,
        RawIncidence.disjointUnion_edgeForm_inr,
        RawIncidence.disjointUnion_edgeForm_inr]
  firstReplacementForm := by
    dsimp only [MoleculeData.disjointUnionData]
    change OSpliceEdgeForms
      ((RawIncidence.disjointUnion source.incidence right.incidence).edgeForm
        (RawIncidence.inlEdge source.incidence right.incidence
          deletion.site.first.lower))
      ((RawIncidence.disjointUnion source.incidence right.incidence).edgeForm
        (RawIncidence.inlEdge source.incidence right.incidence
          deletion.site.first.upper))
      ((RawIncidence.disjointUnion target.incidence right.incidence).edgeForm
        (RawIncidence.inlEdge target.incidence right.incidence
          deletion.firstReplacement))
    simpa [RawIncidence.inlEdge] using
      deletion.firstReplacementForm
  secondReplacementForm := by
    dsimp only [MoleculeData.disjointUnionData]
    change OSpliceEdgeForms
      ((RawIncidence.disjointUnion source.incidence right.incidence).edgeForm
        (RawIncidence.inlEdge source.incidence right.incidence
          deletion.site.second.lower))
      ((RawIncidence.disjointUnion source.incidence right.incidence).edgeForm
        (RawIncidence.inlEdge source.incidence right.incidence
          deletion.site.second.upper))
      ((RawIncidence.disjointUnion target.incidence right.incidence).edgeForm
        (RawIncidence.inlEdge target.incidence right.incidence
          deletion.secondReplacement))
    simpa [RawIncidence.inlEdge] using
      deletion.secondReplacementForm
  portAtom_map := by
    rintro ⟨port, retained⟩
    refine (RawIncidence.disjointUnion_port_cases source.incidence
      right.incidence
      (fun port => ∀ retained :
          (RawIncidence.disjointUnion source.incidence right.incidence).portAtom
              port ≠ (deletion.site.disjointUnionInl right.incidence).atom,
        (RawIncidence.disjointUnion target.incidence right.incidence).portAtom
            (deletion.disjointUnionInlPortEquiv right ⟨port, retained⟩) =
          deletion.disjointUnionInlAtomEquiv right
            ⟨(RawIncidence.disjointUnion source.incidence
              right.incidence).portAtom port, retained⟩) ?_ ?_ port) retained
    · intro sourcePort retained
      have sourceRetained : source.incidence.portAtom sourcePort ≠
          deletion.site.atom := by
        intro h
        exact retained (by
          rw [RawIncidence.disjointUnion_portAtom_inl]
          exact congrArg
            (RawIncidence.inlAtom source.incidence right.incidence) h)
      rw [disjointUnionInlPortEquiv_apply_inl_any
          deletion right sourcePort retained,
        RawIncidence.disjointUnion_portAtom_inl]
      have atomSubtypeEq :
          (⟨(RawIncidence.disjointUnion source.incidence
                right.incidence).portAtom
                (RawIncidence.inlPort source.incidence right.incidence
                  sourcePort), retained⟩ :
            RetainedODeletionAtom
              (deletion.site.disjointUnionInl right.incidence)) =
            ⟨RawIncidence.inlAtom source.incidence right.incidence
                (source.incidence.portAtom sourcePort),
              by
                intro h
                exact sourceRetained ((RawIncidence.inlAtom source.incidence
                  right.incidence).injective h)⟩ := by
        apply Subtype.ext
        exact RawIncidence.disjointUnion_portAtom_inl
          source.incidence right.incidence sourcePort
      rw [atomSubtypeEq, disjointUnionInlAtomEquiv_apply_inl_any]
      exact congrArg (RawIncidence.inlAtom target.incidence right.incidence)
        (deletion.portAtom_map ⟨sourcePort, sourceRetained⟩)
    · intro sourcePort retained
      rw [disjointUnionInlPortEquiv_apply_inr_any
          deletion right sourcePort retained,
        RawIncidence.disjointUnion_portAtom_inr]
      have atomSubtypeEq :
          (⟨(RawIncidence.disjointUnion source.incidence
                right.incidence).portAtom
                (RawIncidence.inrPort source.incidence right.incidence
                  sourcePort), retained⟩ :
            RetainedODeletionAtom
              (deletion.site.disjointUnionInl right.incidence)) =
            ⟨RawIncidence.inrAtom source.incidence right.incidence
                (right.incidence.portAtom sourcePort),
              by
                intro h
                exact RawIncidence.inlAtom_ne_inrAtom source.incidence
                  right.incidence deletion.site.atom
                    (right.incidence.portAtom sourcePort) h.symm⟩ := by
        apply Subtype.ext
        exact RawIncidence.disjointUnion_portAtom_inr
          source.incidence right.incidence sourcePort
      rw [atomSubtypeEq, disjointUnionInlAtomEquiv_apply_inr_any]
  portSide_map := by
    rintro ⟨port, retained⟩
    refine (RawIncidence.disjointUnion_port_cases source.incidence
      right.incidence
      (fun port => ∀ retained :
          (RawIncidence.disjointUnion source.incidence right.incidence).portAtom
              port ≠ (deletion.site.disjointUnionInl right.incidence).atom,
        (RawIncidence.disjointUnion target.incidence right.incidence).portSide
            (deletion.disjointUnionInlPortEquiv right ⟨port, retained⟩) =
          (RawIncidence.disjointUnion source.incidence
            right.incidence).portSide port) ?_ ?_ port) retained
    · intro sourcePort retained
      have sourceRetained : source.incidence.portAtom sourcePort ≠
          deletion.site.atom := by
        intro h
        exact retained (by
          rw [RawIncidence.disjointUnion_portAtom_inl]
          exact congrArg
            (RawIncidence.inlAtom source.incidence right.incidence) h)
      rw [disjointUnionInlPortEquiv_apply_inl_any
          deletion right sourcePort retained,
        RawIncidence.disjointUnion_portSide_inl,
        RawIncidence.disjointUnion_portSide_inl]
      exact deletion.portSide_map ⟨sourcePort, sourceRetained⟩
    · intro sourcePort retained
      rw [disjointUnionInlPortEquiv_apply_inr_any
          deletion right sourcePort retained,
        RawIncidence.disjointUnion_portSide_inr,
        RawIncidence.disjointUnion_portSide_inr]
  portEdge_map := by
    rintro ⟨port, retained⟩
    refine (RawIncidence.disjointUnion_port_cases source.incidence
      right.incidence
      (fun port => ∀ retained :
          (RawIncidence.disjointUnion source.incidence right.incidence).portAtom
              port ≠ (deletion.site.disjointUnionInl right.incidence).atom,
        (RawIncidence.disjointUnion target.incidence right.incidence).portEdge
            (deletion.disjointUnionInlPortEquiv right ⟨port, retained⟩) =
          deletion.disjointUnionInlEdgeMap right
            ((RawIncidence.disjointUnion source.incidence
              right.incidence).portEdge port)) ?_ ?_ port) retained
    · intro sourcePort retained
      have sourceRetained : source.incidence.portAtom sourcePort ≠
          deletion.site.atom := by
        intro h
        exact retained (by
          rw [RawIncidence.disjointUnion_portAtom_inl]
          exact congrArg
            (RawIncidence.inlAtom source.incidence right.incidence) h)
      rw [disjointUnionInlPortEquiv_apply_inl_any
          deletion right sourcePort retained,
        RawIncidence.disjointUnion_portEdge_inl,
        RawIncidence.disjointUnion_portEdge_inl,
        disjointUnionInlEdgeMap_inl]
      exact congrArg (RawIncidence.inlEdge target.incidence right.incidence)
        (deletion.portEdge_map ⟨sourcePort, sourceRetained⟩)
    · intro sourcePort retained
      rw [disjointUnionInlPortEquiv_apply_inr_any
          deletion right sourcePort retained,
        RawIncidence.disjointUnion_portEdge_inr,
        RawIncidence.disjointUnion_portEdge_inr,
        disjointUnionInlEdgeMap_inr]
  lineOfEdge_map := by
    intro edge
    apply RawIncidence.disjointUnion_edge_cases source.incidence right.incidence
      (fun edge =>
        (RawIncidence.disjointUnion target.incidence right.incidence).lineOfEdge
            (deletion.disjointUnionInlEdgeMap right edge) =
          deletion.disjointUnionInlLineEquiv right
            ((RawIncidence.disjointUnion source.incidence
              right.incidence).lineOfEdge edge))
    · intro sourceEdge
      rw [disjointUnionInlEdgeMap_inl,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        disjointUnionInlLineEquiv_inl, deletion.lineOfEdge_map]
    · intro sourceEdge
      rw [disjointUnionInlEdgeMap_inr,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        disjointUnionInlLineEquiv_inr]
  bounds_eq := deletion.bounds_eq
  atomLayer_map := by
    rintro ⟨atom, retained⟩
    refine (RawIncidence.disjointUnion_atom_cases source.incidence
      right.incidence
      (fun atom => ∀ retained : atom ≠
          (deletion.site.disjointUnionInl right.incidence).atom,
        (MoleculeData.disjointUnionData target right
            (disjointUnionInlTargetBoundsEq deletion right bounds_eq)).layers.atomLayer
              (deletion.disjointUnionInlAtomEquiv right ⟨atom, retained⟩) =
          AtomLayer.cast deletion.bounds_eq
            ((MoleculeData.disjointUnionData source right
              bounds_eq).layers.atomLayer atom)) ?_ ?_ atom) retained
    · intro sourceAtom retained
      have sourceRetained : sourceAtom ≠ deletion.site.atom := by
        intro h
        exact retained (congrArg
          (RawIncidence.inlAtom source.incidence right.incidence) h)
      apply Subtype.ext
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlAtomEquiv_apply_inl_any
          deletion right sourceAtom retained,
        MoleculeData.disjointUnionLayers_atomLayer_inl,
        MoleculeData.disjointUnionLayers_atomLayer_inl,
        AtomLayer.val_cast]
      exact (congrArg Subtype.val
        (deletion.atomLayer_map ⟨sourceAtom, sourceRetained⟩)).trans
          (AtomLayer.val_cast deletion.bounds_eq
            (source.layers.atomLayer sourceAtom))
    · intro sourceAtom retained
      apply Subtype.ext
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlAtomEquiv_apply_inr_any
          deletion right sourceAtom retained,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        AtomLayer.val_cast, AtomLayer.val_cast, AtomLayer.val_cast]
  startLayer_map := by
    intro line
    apply RawIncidence.disjointUnion_line_cases source.incidence right.incidence
      (fun line =>
        (MoleculeData.disjointUnionData target right
            (disjointUnionInlTargetBoundsEq deletion right bounds_eq)).layers.startLayer
              (deletion.disjointUnionInlLineEquiv right line) =
          AtomLayer.cast deletion.bounds_eq
            ((MoleculeData.disjointUnionData source right
              bounds_eq).layers.startLayer line))
    · intro sourceLine
      apply Subtype.ext
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlLineEquiv_inl,
        MoleculeData.disjointUnionLayers_startLayer_inl,
        MoleculeData.disjointUnionLayers_startLayer_inl,
        AtomLayer.val_cast]
      exact (congrArg Subtype.val
        (deletion.startLayer_map sourceLine)).trans
          (AtomLayer.val_cast deletion.bounds_eq
            (source.layers.startLayer sourceLine))
    · intro sourceLine
      apply Subtype.ext
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlLineEquiv_inr,
        MoleculeData.disjointUnionLayers_startLayer_inr,
        MoleculeData.disjointUnionLayers_startLayer_inr]
      simp only [AtomLayer.val_cast]
  finishLayer_map := by
    intro line
    apply RawIncidence.disjointUnion_line_cases source.incidence right.incidence
      (fun line =>
        (MoleculeData.disjointUnionData target right
            (disjointUnionInlTargetBoundsEq deletion right bounds_eq)).layers.finishLayer
              (deletion.disjointUnionInlLineEquiv right line) =
          FinishLayer.cast deletion.bounds_eq
            ((MoleculeData.disjointUnionData source right
              bounds_eq).layers.finishLayer line))
    · intro sourceLine
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlLineEquiv_inl,
        MoleculeData.disjointUnionLayers_finishLayer_inl,
        MoleculeData.disjointUnionLayers_finishLayer_inl]
      exact deletion.finishLayer_map sourceLine
    · intro sourceLine
      apply FinishLayer.exactCode_injective
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlLineEquiv_inr,
        MoleculeData.disjointUnionLayers_finishLayer_inr,
        MoleculeData.disjointUnionLayers_finishLayer_inr]
      calc
        FinishLayer.exactCode
            (FinishLayer.cast
              (disjointUnionInlTargetBoundsEq deletion right bounds_eq).symm
              (right.layers.finishLayer sourceLine)) =
            FinishLayer.exactCode (right.layers.finishLayer sourceLine) :=
          FinishLayer.exactCode_cast _ _
        _ = FinishLayer.exactCode
            (FinishLayer.cast bounds_eq.symm
              (right.layers.finishLayer sourceLine)) :=
          (FinishLayer.exactCode_cast bounds_eq.symm _).symm
        _ = FinishLayer.exactCode
            (FinishLayer.cast deletion.bounds_eq
              (FinishLayer.cast bounds_eq.symm
                (right.layers.finishLayer sourceLine))) :=
          (FinishLayer.exactCode_cast deletion.bounds_eq _).symm
  bottomEndEquiv := deletion.disjointUnionInlBottomEndEquiv right
  bottomEndEquiv_edge := by
    rintro ⟨edge, isEnd⟩
    refine (RawIncidence.disjointUnion_edge_cases source.incidence
      right.incidence
      (fun edge => ∀ isEnd :
          (RawIncidence.disjointUnion source.incidence
            right.incidence).IsBottomEnd edge,
        (deletion.disjointUnionInlBottomEndEquiv right
          ⟨edge, isEnd⟩).1 = deletion.disjointUnionInlEdgeMap right edge)
        ?_ ?_ edge) isEnd
    · intro sourceEdge isEnd
      let sourceEnd : source.incidence.BottomEnd :=
        ⟨sourceEdge, (RawIncidence.disjointUnion_isBottomEnd_inl_iff
          source.incidence right.incidence sourceEdge).mp isEnd⟩
      rw [show
        (⟨RawIncidence.inlEdge source.incidence right.incidence sourceEdge,
          isEnd⟩ : (RawIncidence.disjointUnion source.incidence
            right.incidence).BottomEnd) =
          RawIncidence.inlBottomEnd source.incidence right.incidence
            sourceEnd by rfl]
      rw [disjointUnionInlBottomEndEquiv_apply_inl,
        disjointUnionInlEdgeMap_inl]
      change RawIncidence.inlEdge target.incidence right.incidence
          (deletion.bottomEndEquiv sourceEnd).1 = _
      rw [deletion.bottomEndEquiv_edge]
    · intro sourceEdge isEnd
      let sourceEnd : right.incidence.BottomEnd :=
        ⟨sourceEdge, (RawIncidence.disjointUnion_isBottomEnd_inr_iff
          source.incidence right.incidence sourceEdge).mp isEnd⟩
      rw [show
        (⟨RawIncidence.inrEdge source.incidence right.incidence sourceEdge,
          isEnd⟩ : (RawIncidence.disjointUnion source.incidence
            right.incidence).BottomEnd) =
          RawIncidence.inrBottomEnd source.incidence right.incidence
            sourceEnd by rfl]
      rw [disjointUnionInlBottomEndEquiv_apply_inr,
        disjointUnionInlEdgeMap_inr]
      rfl
  topEndEquiv := deletion.disjointUnionInlTopEndEquiv right
  topEndEquiv_edge := by
    rintro ⟨edge, isEnd⟩
    refine (RawIncidence.disjointUnion_edge_cases source.incidence
      right.incidence
      (fun edge => ∀ isEnd :
          (RawIncidence.disjointUnion source.incidence
            right.incidence).IsTopEnd edge,
        (deletion.disjointUnionInlTopEndEquiv right
          ⟨edge, isEnd⟩).1 = deletion.disjointUnionInlEdgeMap right edge)
        ?_ ?_ edge) isEnd
    · intro sourceEdge isEnd
      let sourceEnd : source.incidence.TopEnd :=
        ⟨sourceEdge, (RawIncidence.disjointUnion_isTopEnd_inl_iff
          source.incidence right.incidence sourceEdge).mp isEnd⟩
      rw [show
        (⟨RawIncidence.inlEdge source.incidence right.incidence sourceEdge,
          isEnd⟩ : (RawIncidence.disjointUnion source.incidence
            right.incidence).TopEnd) =
          RawIncidence.inlTopEnd source.incidence right.incidence
            sourceEnd by rfl]
      rw [disjointUnionInlTopEndEquiv_apply_inl,
        disjointUnionInlEdgeMap_inl]
      change RawIncidence.inlEdge target.incidence right.incidence
          (deletion.topEndEquiv sourceEnd).1 = _
      rw [deletion.topEndEquiv_edge]
    · intro sourceEdge isEnd
      let sourceEnd : right.incidence.TopEnd :=
        ⟨sourceEdge, (RawIncidence.disjointUnion_isTopEnd_inr_iff
          source.incidence right.incidence sourceEdge).mp isEnd⟩
      rw [show
        (⟨RawIncidence.inrEdge source.incidence right.incidence sourceEdge,
          isEnd⟩ : (RawIncidence.disjointUnion source.incidence
            right.incidence).TopEnd) =
          RawIncidence.inrTopEnd source.incidence right.incidence
            sourceEnd by rfl]
      rw [disjointUnionInlTopEndEquiv_apply_inr,
        disjointUnionInlEdgeMap_inr]
      rfl
  linkEnds_map := by
    intro link
    apply RawIncidence.disjointUnion_link_cases source.incidence right.incidence
      (fun link =>
        (MoleculeData.disjointUnionData target right
            (disjointUnionInlTargetBoundsEq deletion right bounds_eq)).links.linkEnds
              (deletion.disjointUnionInlLinkEquiv right link) =
          Sym2.map (deletion.disjointUnionInlBottomEndEquiv right)
            ((MoleculeData.disjointUnionData source right
              bounds_eq).links.linkEnds link))
    · intro sourceLink
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlLinkEquiv_inl,
        MoleculeData.disjointUnionLinks_linkEnds_inl,
        MoleculeData.disjointUnionLinks_linkEnds_inl,
        deletion.linkEnds_map]
      induction source.links.linkEnds sourceLink using Sym2.inductionOn with
      | _ first second => simp
    · intro sourceLink
      dsimp only [MoleculeData.disjointUnionData]
      rw [disjointUnionInlLinkEquiv_inr,
        MoleculeData.disjointUnionLinks_linkEnds_inr,
        MoleculeData.disjointUnionLinks_linkEnds_inr]
      induction right.links.linkEnds sourceLink using Sym2.inductionOn with
      | _ first second => simp
  sameMaximalOvSegment_iff := by
    intro first second
    apply RawIncidence.disjointUnion_edge_cases source.incidence right.incidence
      (fun first => ∀ second,
        (RawIncidence.disjointUnion target.incidence right.incidence).SameMaximalOvSegment
            (deletion.disjointUnionInlEdgeMap right first)
            (deletion.disjointUnionInlEdgeMap right second) ↔
          (RawIncidence.disjointUnion source.incidence
            right.incidence).SameMaximalOvSegment first second)
    · intro firstSource second
      obtain ⟨secondSource, rfl⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv source.incidence
          right.incidence).surjective second
      cases secondSource with
      | inl secondSource =>
        rw [show
          RawIncidence.disjointUnionEdgeEquiv source.incidence right.incidence
              (.inl secondSource) =
            RawIncidence.inlEdge source.incidence right.incidence
              secondSource by rfl]
        rw [disjointUnionInlEdgeMap_inl, disjointUnionInlEdgeMap_inl]
        rw [RawIncidence.disjointUnion_sameMaximalOvSegment_inl_iff,
          RawIncidence.disjointUnion_sameMaximalOvSegment_inl_iff,
          deletion.sameMaximalOvSegment_iff]
      | inr secondSource =>
        rw [show
          RawIncidence.disjointUnionEdgeEquiv source.incidence right.incidence
              (.inr secondSource) =
            RawIncidence.inrEdge source.incidence right.incidence
              secondSource by rfl]
        rw [disjointUnionInlEdgeMap_inl, disjointUnionInlEdgeMap_inr]
        constructor
        · intro h
          exact False.elim
            (RawIncidence.not_disjointUnion_sameMaximalOvSegment_inl_inr
              target.incidence right.incidence
                (deletion.edgeMap firstSource) secondSource h)
        · intro h
          exact False.elim
            (RawIncidence.not_disjointUnion_sameMaximalOvSegment_inl_inr
              source.incidence right.incidence firstSource secondSource h)
    · intro firstSource second
      obtain ⟨secondSource, rfl⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv source.incidence
          right.incidence).surjective second
      cases secondSource with
      | inl secondSource =>
        rw [show
          RawIncidence.disjointUnionEdgeEquiv source.incidence right.incidence
              (.inl secondSource) =
            RawIncidence.inlEdge source.incidence right.incidence
              secondSource by rfl]
        rw [disjointUnionInlEdgeMap_inr, disjointUnionInlEdgeMap_inl]
        constructor
        · intro h
          exact False.elim
            (RawIncidence.not_disjointUnion_sameMaximalOvSegment_inl_inr
              target.incidence right.incidence
                (deletion.edgeMap secondSource) firstSource
                  ((RawIncidence.disjointUnion target.incidence
                    right.incidence).sameMaximalOvSegment_symm h))
        · intro h
          exact False.elim
            (RawIncidence.not_disjointUnion_sameMaximalOvSegment_inl_inr
              source.incidence right.incidence secondSource firstSource
                ((RawIncidence.disjointUnion source.incidence
                  right.incidence).sameMaximalOvSegment_symm h))
      | inr secondSource =>
        rw [show
          RawIncidence.disjointUnionEdgeEquiv source.incidence right.incidence
              (.inr secondSource) =
            RawIncidence.inrEdge source.incidence right.incidence
              secondSource by rfl]
        rw [disjointUnionInlEdgeMap_inr, disjointUnionInlEdgeMap_inr]
        rw [RawIncidence.disjointUnion_sameMaximalOvSegment_inr_iff,
          RawIncidence.disjointUnion_sameMaximalOvSegment_inr_iff]

end ODeletion

namespace RawIncidence

/-! ## Exact exchange of the two canonical summands -/

/-- Exchange the two atom summands while retaining the canonical finite
names used by `RawIncidence.disjointUnion`. -/
def disjointUnionCommAtomEquiv (left right : RawIncidence) :
    (disjointUnion left right).Atom ≃ (disjointUnion right left).Atom :=
  (disjointUnionAtomEquiv left right).symm |>.trans
    ((Equiv.sumComm left.Atom right.Atom).trans
      (disjointUnionAtomEquiv right left))

/-- Exchange the two edge summands while retaining the canonical finite
names used by `RawIncidence.disjointUnion`. -/
def disjointUnionCommEdgeEquiv (left right : RawIncidence) :
    (disjointUnion left right).Edge ≃ (disjointUnion right left).Edge :=
  (disjointUnionEdgeEquiv left right).symm |>.trans
    ((Equiv.sumComm left.Edge right.Edge).trans
      (disjointUnionEdgeEquiv right left))

/-- Exchange the two port summands while retaining the canonical finite
names used by `RawIncidence.disjointUnion`. -/
def disjointUnionCommPortEquiv (left right : RawIncidence) :
    (disjointUnion left right).Port ≃ (disjointUnion right left).Port :=
  (disjointUnionPortEquiv left right).symm |>.trans
    ((Equiv.sumComm left.Port right.Port).trans
      (disjointUnionPortEquiv right left))

/-- Exchange the two particle-line summands while retaining the canonical
finite names used by `RawIncidence.disjointUnion`. -/
def disjointUnionCommLineEquiv (left right : RawIncidence) :
    (disjointUnion left right).Line ≃ (disjointUnion right left).Line :=
  (disjointUnionLineEquiv left right).symm |>.trans
    ((Equiv.sumComm left.Line right.Line).trans
      (disjointUnionLineEquiv right left))

/-- Exchange the two initial-link summands while retaining the canonical
finite names used by `RawIncidence.disjointUnion`. -/
def disjointUnionCommLinkEquiv (left right : RawIncidence) :
    (disjointUnion left right).Link ≃ (disjointUnion right left).Link :=
  (disjointUnionLinkEquiv left right).symm |>.trans
    ((Equiv.sumComm left.Link right.Link).trans
      (disjointUnionLinkEquiv right left))

@[simp]
theorem disjointUnionCommAtomEquiv_inl (left right : RawIncidence)
    (atom : left.Atom) :
    disjointUnionCommAtomEquiv left right (inlAtom left right atom) =
      inrAtom right left atom := by
  simp [disjointUnionCommAtomEquiv, inlAtom, inrAtom]

@[simp]
theorem disjointUnionCommAtomEquiv_inr (left right : RawIncidence)
    (atom : right.Atom) :
    disjointUnionCommAtomEquiv left right (inrAtom left right atom) =
      inlAtom right left atom := by
  simp [disjointUnionCommAtomEquiv, inlAtom, inrAtom]

@[simp]
theorem disjointUnionCommAtomEquiv_symm_inl (left right : RawIncidence)
    (atom : right.Atom) :
    (disjointUnionCommAtomEquiv left right).symm
        (inlAtom right left atom) = inrAtom left right atom := by
  apply (disjointUnionCommAtomEquiv left right).injective
  rw [Equiv.apply_symm_apply, disjointUnionCommAtomEquiv_inr]

@[simp]
theorem disjointUnionCommAtomEquiv_symm_inr (left right : RawIncidence)
    (atom : left.Atom) :
    (disjointUnionCommAtomEquiv left right).symm
        (inrAtom right left atom) = inlAtom left right atom := by
  apply (disjointUnionCommAtomEquiv left right).injective
  rw [Equiv.apply_symm_apply, disjointUnionCommAtomEquiv_inl]

@[simp]
theorem disjointUnionCommEdgeEquiv_inl (left right : RawIncidence)
    (edge : left.Edge) :
    disjointUnionCommEdgeEquiv left right (inlEdge left right edge) =
      inrEdge right left edge := by
  simp [disjointUnionCommEdgeEquiv, inlEdge, inrEdge]

@[simp]
theorem disjointUnionCommEdgeEquiv_inr (left right : RawIncidence)
    (edge : right.Edge) :
    disjointUnionCommEdgeEquiv left right (inrEdge left right edge) =
      inlEdge right left edge := by
  simp [disjointUnionCommEdgeEquiv, inlEdge, inrEdge]

@[simp]
theorem disjointUnionCommEdgeEquiv_symm_inl (left right : RawIncidence)
    (edge : right.Edge) :
    (disjointUnionCommEdgeEquiv left right).symm
        (inlEdge right left edge) = inrEdge left right edge := by
  apply (disjointUnionCommEdgeEquiv left right).injective
  rw [Equiv.apply_symm_apply, disjointUnionCommEdgeEquiv_inr]

@[simp]
theorem disjointUnionCommEdgeEquiv_symm_inr (left right : RawIncidence)
    (edge : left.Edge) :
    (disjointUnionCommEdgeEquiv left right).symm
        (inrEdge right left edge) = inlEdge left right edge := by
  apply (disjointUnionCommEdgeEquiv left right).injective
  rw [Equiv.apply_symm_apply, disjointUnionCommEdgeEquiv_inl]

@[simp]
theorem disjointUnionCommPortEquiv_inl (left right : RawIncidence)
    (port : left.Port) :
    disjointUnionCommPortEquiv left right (inlPort left right port) =
      inrPort right left port := by
  simp [disjointUnionCommPortEquiv, inlPort, inrPort]

@[simp]
theorem disjointUnionCommPortEquiv_inr (left right : RawIncidence)
    (port : right.Port) :
    disjointUnionCommPortEquiv left right (inrPort left right port) =
      inlPort right left port := by
  simp [disjointUnionCommPortEquiv, inlPort, inrPort]

@[simp]
theorem disjointUnionCommLineEquiv_inl (left right : RawIncidence)
    (line : left.Line) :
    disjointUnionCommLineEquiv left right (inlLine left right line) =
      inrLine right left line := by
  simp [disjointUnionCommLineEquiv, inlLine, inrLine]

@[simp]
theorem disjointUnionCommLineEquiv_inr (left right : RawIncidence)
    (line : right.Line) :
    disjointUnionCommLineEquiv left right (inrLine left right line) =
      inlLine right left line := by
  simp [disjointUnionCommLineEquiv, inlLine, inrLine]

@[simp]
theorem disjointUnionCommLinkEquiv_inl (left right : RawIncidence)
    (link : left.Link) :
    disjointUnionCommLinkEquiv left right (inlLink left right link) =
      inrLink right left link := by
  simp [disjointUnionCommLinkEquiv, inlLink, inrLink]

@[simp]
theorem disjointUnionCommLinkEquiv_inr (left right : RawIncidence)
    (link : right.Link) :
    disjointUnionCommLinkEquiv left right (inrLink left right link) =
      inlLink right left link := by
  simp [disjointUnionCommLinkEquiv, inlLink, inrLink]

end RawIncidence

namespace RawIncidenceIso

/-- The exact raw-incidence isomorphism exchanging the two summands of the
canonical disjoint union. -/
def disjointUnionComm (left right : RawIncidence) :
    RawIncidenceIso (RawIncidence.disjointUnion left right)
      (RawIncidence.disjointUnion right left) where
  atomEquiv := RawIncidence.disjointUnionCommAtomEquiv left right
  edgeEquiv := RawIncidence.disjointUnionCommEdgeEquiv left right
  portEquiv := RawIncidence.disjointUnionCommPortEquiv left right
  lineEquiv := RawIncidence.disjointUnionCommLineEquiv left right
  linkEquiv := RawIncidence.disjointUnionCommLinkEquiv left right
  atomKind_map atom := by
    apply RawIncidence.disjointUnion_atom_cases left right
      (fun atom =>
        (RawIncidence.disjointUnion right left).atomKind
            (RawIncidence.disjointUnionCommAtomEquiv left right atom) =
          (RawIncidence.disjointUnion left right).atomKind atom)
    · intro source
      rw [RawIncidence.disjointUnionCommAtomEquiv_inl,
        RawIncidence.disjointUnion_atomKind_inr,
        RawIncidence.disjointUnion_atomKind_inl]
    · intro source
      rw [RawIncidence.disjointUnionCommAtomEquiv_inr,
        RawIncidence.disjointUnion_atomKind_inl,
        RawIncidence.disjointUnion_atomKind_inr]
  edgeForm_map edge := by
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge =>
        (RawIncidence.disjointUnion right left).edgeForm
            (RawIncidence.disjointUnionCommEdgeEquiv left right edge) =
          (RawIncidence.disjointUnion left right).edgeForm edge)
    · intro source
      rw [RawIncidence.disjointUnionCommEdgeEquiv_inl,
        RawIncidence.disjointUnion_edgeForm_inr,
        RawIncidence.disjointUnion_edgeForm_inl]
    · intro source
      rw [RawIncidence.disjointUnionCommEdgeEquiv_inr,
        RawIncidence.disjointUnion_edgeForm_inl,
        RawIncidence.disjointUnion_edgeForm_inr]
  portEdge_map port := by
    apply RawIncidence.disjointUnion_port_cases left right
      (fun port =>
        (RawIncidence.disjointUnion right left).portEdge
            (RawIncidence.disjointUnionCommPortEquiv left right port) =
          RawIncidence.disjointUnionCommEdgeEquiv left right
            ((RawIncidence.disjointUnion left right).portEdge port))
    · intro source
      rw [RawIncidence.disjointUnionCommPortEquiv_inl,
        RawIncidence.disjointUnion_portEdge_inr,
        RawIncidence.disjointUnion_portEdge_inl,
        RawIncidence.disjointUnionCommEdgeEquiv_inl]
    · intro source
      rw [RawIncidence.disjointUnionCommPortEquiv_inr,
        RawIncidence.disjointUnion_portEdge_inl,
        RawIncidence.disjointUnion_portEdge_inr,
        RawIncidence.disjointUnionCommEdgeEquiv_inr]
  portAtom_map port := by
    apply RawIncidence.disjointUnion_port_cases left right
      (fun port =>
        (RawIncidence.disjointUnion right left).portAtom
            (RawIncidence.disjointUnionCommPortEquiv left right port) =
          RawIncidence.disjointUnionCommAtomEquiv left right
            ((RawIncidence.disjointUnion left right).portAtom port))
    · intro source
      rw [RawIncidence.disjointUnionCommPortEquiv_inl,
        RawIncidence.disjointUnion_portAtom_inr,
        RawIncidence.disjointUnion_portAtom_inl,
        RawIncidence.disjointUnionCommAtomEquiv_inl]
    · intro source
      rw [RawIncidence.disjointUnionCommPortEquiv_inr,
        RawIncidence.disjointUnion_portAtom_inl,
        RawIncidence.disjointUnion_portAtom_inr,
        RawIncidence.disjointUnionCommAtomEquiv_inr]
  portSide_map port := by
    apply RawIncidence.disjointUnion_port_cases left right
      (fun port =>
        (RawIncidence.disjointUnion right left).portSide
            (RawIncidence.disjointUnionCommPortEquiv left right port) =
          (RawIncidence.disjointUnion left right).portSide port)
    · intro source
      rw [RawIncidence.disjointUnionCommPortEquiv_inl,
        RawIncidence.disjointUnion_portSide_inr,
        RawIncidence.disjointUnion_portSide_inl]
    · intro source
      rw [RawIncidence.disjointUnionCommPortEquiv_inr,
        RawIncidence.disjointUnion_portSide_inl,
        RawIncidence.disjointUnion_portSide_inr]
  lineOfEdge_map edge := by
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge =>
        (RawIncidence.disjointUnion right left).lineOfEdge
            (RawIncidence.disjointUnionCommEdgeEquiv left right edge) =
          RawIncidence.disjointUnionCommLineEquiv left right
            ((RawIncidence.disjointUnion left right).lineOfEdge edge))
    · intro source
      rw [RawIncidence.disjointUnionCommEdgeEquiv_inl,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        RawIncidence.disjointUnionCommLineEquiv_inl]
    · intro source
      rw [RawIncidence.disjointUnionCommEdgeEquiv_inr,
        RawIncidence.disjointUnion_lineOfEdge_inl,
        RawIncidence.disjointUnion_lineOfEdge_inr,
        RawIncidence.disjointUnionCommLineEquiv_inr]

@[simp]
theorem disjointUnionComm_atomEquiv_inl
    (left right : RawIncidence) (atom : left.Atom) :
    (disjointUnionComm left right).atomEquiv
        (RawIncidence.inlAtom left right atom) =
      RawIncidence.inrAtom right left atom :=
  RawIncidence.disjointUnionCommAtomEquiv_inl left right atom

@[simp]
theorem disjointUnionComm_atomEquiv_inr
    (left right : RawIncidence) (atom : right.Atom) :
    (disjointUnionComm left right).atomEquiv
        (RawIncidence.inrAtom left right atom) =
      RawIncidence.inlAtom right left atom :=
  RawIncidence.disjointUnionCommAtomEquiv_inr left right atom

@[simp]
theorem disjointUnionComm_lineEquiv_inl
    (left right : RawIncidence) (line : left.Line) :
    (disjointUnionComm left right).lineEquiv
        (RawIncidence.inlLine left right line) =
      RawIncidence.inrLine right left line :=
  RawIncidence.disjointUnionCommLineEquiv_inl left right line

@[simp]
theorem disjointUnionComm_lineEquiv_inr
    (left right : RawIncidence) (line : right.Line) :
    (disjointUnionComm left right).lineEquiv
        (RawIncidence.inrLine left right line) =
      RawIncidence.inlLine right left line :=
  RawIncidence.disjointUnionCommLineEquiv_inr left right line

@[simp]
theorem disjointUnionComm_linkEquiv_inl
    (left right : RawIncidence) (link : left.Link) :
    (disjointUnionComm left right).linkEquiv
        (RawIncidence.inlLink left right link) =
      RawIncidence.inrLink right left link :=
  RawIncidence.disjointUnionCommLinkEquiv_inl left right link

@[simp]
theorem disjointUnionComm_linkEquiv_inr
    (left right : RawIncidence) (link : right.Link) :
    (disjointUnionComm left right).linkEquiv
        (RawIncidence.inrLink left right link) =
      RawIncidence.inlLink right left link :=
  RawIncidence.disjointUnionCommLinkEquiv_inr left right link

@[simp]
theorem disjointUnionComm_bottomEndEquiv_inl
    (left right : RawIncidence) (endEdge : left.BottomEnd) :
    (disjointUnionComm left right).bottomEndEquiv
        (RawIncidence.inlBottomEnd left right endEdge) =
      RawIncidence.inrBottomEnd right left endEdge := by
  apply Subtype.ext
  exact RawIncidence.disjointUnionCommEdgeEquiv_inl left right endEdge.1

@[simp]
theorem disjointUnionComm_bottomEndEquiv_inr
    (left right : RawIncidence) (endEdge : right.BottomEnd) :
    (disjointUnionComm left right).bottomEndEquiv
        (RawIncidence.inrBottomEnd left right endEdge) =
      RawIncidence.inlBottomEnd right left endEdge := by
  apply Subtype.ext
  exact RawIncidence.disjointUnionCommEdgeEquiv_inr left right endEdge.1

end RawIncidenceIso

namespace MoleculeDataIso

/-- The exact molecule-data isomorphism exchanging the two summands.  The
reverse bounds equality in the target is part of the displayed target rather
than an implicit identification. -/
def disjointUnionComm (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    MoleculeDataIso
      (MoleculeData.disjointUnionData left right bounds_eq)
      (MoleculeData.disjointUnionData right left bounds_eq.symm) where
  incidenceIso := RawIncidenceIso.disjointUnionComm
    left.incidence right.incidence
  bounds_eq := bounds_eq
  atomLayer_map atom := by
    apply RawIncidence.disjointUnion_atom_cases left.incidence right.incidence
      (fun atom =>
        ((MoleculeData.disjointUnionData right left
          bounds_eq.symm).layers.atomLayer
            ((RawIncidenceIso.disjointUnionComm left.incidence
              right.incidence).atomEquiv atom)).1 =
          ((MoleculeData.disjointUnionData left right
            bounds_eq).layers.atomLayer atom).1)
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_atomEquiv_inl,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        MoleculeData.disjointUnionLayers_atomLayer_inl,
        AtomLayer.val_cast]
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_atomEquiv_inr,
        MoleculeData.disjointUnionLayers_atomLayer_inl,
        MoleculeData.disjointUnionLayers_atomLayer_inr,
        AtomLayer.val_cast]
  startLayer_map line := by
    apply RawIncidence.disjointUnion_line_cases left.incidence right.incidence
      (fun line =>
        ((MoleculeData.disjointUnionData right left
          bounds_eq.symm).layers.startLayer
            ((RawIncidenceIso.disjointUnionComm left.incidence
              right.incidence).lineEquiv line)).1 =
          ((MoleculeData.disjointUnionData left right
            bounds_eq).layers.startLayer line).1)
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_lineEquiv_inl,
        MoleculeData.disjointUnionLayers_startLayer_inr,
        MoleculeData.disjointUnionLayers_startLayer_inl,
        AtomLayer.val_cast]
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_lineEquiv_inr,
        MoleculeData.disjointUnionLayers_startLayer_inl,
        MoleculeData.disjointUnionLayers_startLayer_inr,
        AtomLayer.val_cast]
  finishLayer_map line := by
    apply RawIncidence.disjointUnion_line_cases left.incidence right.incidence
      (fun line =>
        FinishLayer.exactCode
            ((MoleculeData.disjointUnionData right left
              bounds_eq.symm).layers.finishLayer
                ((RawIncidenceIso.disjointUnionComm left.incidence
                  right.incidence).lineEquiv line)) =
          FinishLayer.exactCode
            ((MoleculeData.disjointUnionData left right
              bounds_eq).layers.finishLayer line))
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_lineEquiv_inl,
        MoleculeData.disjointUnionLayers_finishLayer_inr,
        MoleculeData.disjointUnionLayers_finishLayer_inl]
      exact FinishLayer.exactCode_cast bounds_eq.symm.symm
        (left.layers.finishLayer source)
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_lineEquiv_inr,
        MoleculeData.disjointUnionLayers_finishLayer_inl,
        MoleculeData.disjointUnionLayers_finishLayer_inr]
      exact (FinishLayer.exactCode_cast bounds_eq.symm
        (right.layers.finishLayer source)).symm
  linkEnds_map link := by
    apply RawIncidence.disjointUnion_link_cases left.incidence right.incidence
      (fun link =>
        (MoleculeData.disjointUnionData right left
            bounds_eq.symm).links.linkEnds
              ((RawIncidenceIso.disjointUnionComm left.incidence
                right.incidence).linkEquiv link) =
          Sym2.map
            (RawIncidenceIso.disjointUnionComm left.incidence
              right.incidence).bottomEndEquiv
            ((MoleculeData.disjointUnionData left right
              bounds_eq).links.linkEnds link))
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_linkEquiv_inl,
        MoleculeData.disjointUnionLinks_linkEnds_inr,
        MoleculeData.disjointUnionLinks_linkEnds_inl]
      induction left.links.linkEnds source using Sym2.inductionOn with
      | _ first second => simp
    · intro source
      dsimp only [MoleculeData.disjointUnionData]
      rw [RawIncidenceIso.disjointUnionComm_linkEquiv_inr,
        MoleculeData.disjointUnionLinks_linkEnds_inl,
        MoleculeData.disjointUnionLinks_linkEnds_inr]
      induction right.links.linkEnds source using Sym2.inductionOn with
      | _ first second => simp

end MoleculeDataIso

namespace ODeletion

/-- Lift a deletion in the right input summand.  The source is kept in the
displayed left-right order, while the target is displayed in right-left
order.  This explicit exchange is what permits a right deletion without
silently identifying the two different canonical finite namings. -/
def disjointUnionInrToSwappedTarget
    {source target : MoleculeData} (deletion : ODeletion source target)
    (left : MoleculeData) (leftWellFormed : left.WellFormed)
    (bounds_eq : left.layers.bounds = source.layers.bounds) :
    ODeletion
      (MoleculeData.disjointUnionData left source bounds_eq)
      (MoleculeData.disjointUnionData target left
        (deletion.bounds_eq.symm.trans bounds_eq.symm)) := by
  let lifted := deletion.disjointUnionInl left leftWellFormed bounds_eq.symm
  let exchange := MoleculeDataIso.disjointUnionComm
    source left bounds_eq.symm
  exact lifted.precomposeSourceIso exchange

/-- The right-summand lift selects the injected source O-atom. -/
@[simp]
theorem disjointUnionInrToSwappedTarget_site_atom
    {source target : MoleculeData} (deletion : ODeletion source target)
    (left : MoleculeData) (leftWellFormed : left.WellFormed)
    (bounds_eq : left.layers.bounds = source.layers.bounds) :
    (deletion.disjointUnionInrToSwappedTarget left leftWellFormed
      bounds_eq).site.atom =
        RawIncidence.inrAtom left.incidence source.incidence
          deletion.site.atom := by
  change RawIncidence.disjointUnionCommAtomEquiv source.incidence
      left.incidence (deletion.site.disjointUnionInl left.incidence).atom = _
  rw [ODeletionSite.disjointUnionInl_atom,
    RawIncidence.disjointUnionCommAtomEquiv_inl]

/-- On a deleted-side source edge, the right lift applies the original edge
map and places its result in the left summand of the exchanged target. -/
@[simp]
theorem disjointUnionInrToSwappedTarget_edgeMap_inr
    {source target : MoleculeData} (deletion : ODeletion source target)
    (left : MoleculeData) (leftWellFormed : left.WellFormed)
    (bounds_eq : left.layers.bounds = source.layers.bounds)
    (edge : source.incidence.Edge) :
    (deletion.disjointUnionInrToSwappedTarget left leftWellFormed
      bounds_eq).edgeMap
        (RawIncidence.inrEdge left.incidence source.incidence edge) =
      RawIncidence.inlEdge target.incidence left.incidence
        (deletion.edgeMap edge) := by
  change deletion.disjointUnionInlEdgeMap left
      ((RawIncidence.disjointUnionCommEdgeEquiv source.incidence
        left.incidence).symm
          (RawIncidence.inrEdge left.incidence source.incidence edge)) = _
  rw [RawIncidence.disjointUnionCommEdgeEquiv_symm_inr,
    disjointUnionInlEdgeMap_inl]

/-- On an unchanged left source edge, the right lift only moves the edge to
the right summand of the exchanged target. -/
@[simp]
theorem disjointUnionInrToSwappedTarget_edgeMap_inl
    {source target : MoleculeData} (deletion : ODeletion source target)
    (left : MoleculeData) (leftWellFormed : left.WellFormed)
    (bounds_eq : left.layers.bounds = source.layers.bounds)
    (edge : left.incidence.Edge) :
    (deletion.disjointUnionInrToSwappedTarget left leftWellFormed
      bounds_eq).edgeMap
        (RawIncidence.inlEdge left.incidence source.incidence edge) =
      RawIncidence.inrEdge target.incidence left.incidence edge := by
  change deletion.disjointUnionInlEdgeMap left
      ((RawIncidence.disjointUnionCommEdgeEquiv source.incidence
        left.incidence).symm
          (RawIncidence.inlEdge left.incidence source.incidence edge)) = _
  rw [RawIncidence.disjointUnionCommEdgeEquiv_symm_inl,
    disjointUnionInlEdgeMap_inr]

end ODeletion

namespace MoleculeData

/-- A disjoint union of two C-molecule incidences is again a C-molecule.
This is the terminal fact used after both supplied deletion sequences have
finished. -/
theorem disjointUnionData_isCMolecule
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (leftC : left.IsCMolecule) (rightC : right.IsCMolecule) :
    (disjointUnionData left right bounds_eq).IsCMolecule := by
  intro atom
  apply RawIncidence.disjointUnion_atom_cases left.incidence right.incidence
    (fun atom =>
      (disjointUnionData left right bounds_eq).incidence.atomKind atom = .C)
  · intro source
    change (RawIncidence.disjointUnion left.incidence
      right.incidence).atomKind
        (RawIncidence.inlAtom left.incidence right.incidence source) = .C
    rw [RawIncidence.disjointUnion_atomKind_inl]
    exact leftC source
  · intro source
    change (RawIncidence.disjointUnion left.incidence
      right.incidence).atomKind
        (RawIncidence.inrAtom left.incidence right.incidence source) = .C
    rw [RawIncidence.disjointUnion_atomKind_inr]
    exact rightC source

end MoleculeData

namespace AllODeletion

/-- Change only the source presentation of a complete deletion sequence.
The terminal carrier is retained when the sequence has a first step; for a
zero-step sequence the renamed source is itself a C-molecule and is used as
the terminal carrier. -/
noncomputable def precomposeSourceIsoToCMolecule
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) :
    AllODeletedCMolecule source := by
  cases deletion with
  | done data wellFormed isCMolecule =>
      exact ⟨source, .done source
        (sourceIso.symm.wellFormed wellFormed)
        (sourceIso.incidenceIso.symm.isCMolecule isCMolecule)⟩
  | @step _ middle _ first rest =>
      exact ⟨target,
        .step (first.precomposeSourceIso sourceIso.symm) rest⟩

/-- Lift a complete deletion sequence in the left summand when the fixed
right summand is already a C-molecule.  Every nonterminal step is the exact
one-step union lift above, and the terminal step uses the literal disjoint
union of the two C-molecules. -/
noncomputable def disjointUnionInlWithCMolecule
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (right : MoleculeData) (rightWellFormed : right.WellFormed)
    (rightC : right.IsCMolecule)
    (bounds_eq : source.layers.bounds = right.layers.bounds) :
    AllODeletedCMolecule
      (MoleculeData.disjointUnionData source right bounds_eq) := by
  cases deletion with
  | done _ wellFormed isCMolecule =>
      exact ⟨MoleculeData.disjointUnionData source right bounds_eq,
        .done _
          (MoleculeData.disjointUnionData_wellFormed source right bounds_eq
            wellFormed rightWellFormed)
          (MoleculeData.disjointUnionData_isCMolecule source right bounds_eq
            isCMolecule rightC)⟩
  | @step _ middle terminal first rest =>
      let firstLift := first.disjointUnionInl right rightWellFormed bounds_eq
      let recursive := rest.disjointUnionInlWithCMolecule right
        rightWellFormed rightC (first.bounds_eq.symm.trans bounds_eq)
      exact ⟨recursive.target, .step firstLift recursive.deletion⟩

/-- Concatenate the two supplied complete deletion sequences on the genuine
disjoint-union carrier.  Left steps retain the displayed summand order.  Once
the left side is terminal, the right sequence is lifted in the exchanged
presentation and its source is transported back by the explicit summand
exchange isomorphism. -/
noncomputable def disjointUnionToCMolecule
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (bounds_eq : leftSource.layers.bounds = rightSource.layers.bounds) :
    AllODeletedCMolecule
      (MoleculeData.disjointUnionData leftSource rightSource bounds_eq) := by
  cases leftDeletion with
  | done _ leftWellFormed leftC =>
      let rightLift := rightDeletion.disjointUnionInlWithCMolecule leftSource
        leftWellFormed leftC bounds_eq.symm
      let exchange := MoleculeDataIso.disjointUnionComm
        leftSource rightSource bounds_eq
      exact precomposeSourceIsoToCMolecule exchange rightLift.deletion
  | @step _ middle terminal first rest =>
      let firstLift := first.disjointUnionInl rightSource
        rightDeletion.source_wellFormed bounds_eq
      let recursive := disjointUnionToCMolecule rest rightDeletion
        (first.bounds_eq.symm.trans bounds_eq)
      exact ⟨recursive.target, .step firstLift recursive.deletion⟩

end AllODeletion

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The genuine Definition-5.7 one-layer disjoint union inherits a complete
O-deletion from complete deletion certificates for its two input molecules.
This closes the `globalDeletion` carrier required by a future reconstruction
family, without asserting the remaining deleted-edge or oriented-segment
coherence fields. -/
def definition57OneLayerDisjointUnionGlobalDeletion
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftDeletion : AllODeletedCMolecule left.molecule.data)
    (rightDeletion : AllODeletedCMolecule right.molecule.data) :
    AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data :=
  AllODeletion.disjointUnionToCMolecule leftDeletion.deletion
    rightDeletion.deletion
      (definition57OneLayerDisjointUnion_bounds_eq left right)

end

end Boltzmann.HardSphere
