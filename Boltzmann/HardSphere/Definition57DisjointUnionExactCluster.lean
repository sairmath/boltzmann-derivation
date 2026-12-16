module

public import Boltzmann.HardSphere.Definition57OneLayerDisjointUnionRealization
public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Exact all-O-deleted clusters of a genuine one-layer disjoint union

This file attacks the first local carrier field isolated by the exact
equation-(5.10) disjoint-union boundary.  It works from the literal
`RawIncidence.DeletedCluster` quotient: the generating relation retains
C-atom incidence and serial passage through deleted O-atoms.

The first goal is an explicit equivalence from the sum of the two source
exact-cluster carriers to the exact clusters of the genuine Definition-5.7
one-layer union.  No quotient equivalence is postulated.

The second goal is to identify exactly what is additionally required to
reuse source Definition-5.3 cluster reconstructions.  Such a reconstruction
contains line, C-atom, deleted-edge, and oriented-order data, so equality of
cluster quotients alone is not enough.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-! ## Reflection of the all-O-deleted generating relation -/

/-- Serial incidence between injected left data is reflected exactly. -/
@[simp]
theorem disjointUnion_serialAt_inl_iff
    (left right : RawIncidence) (atom : left.Atom)
    (bottom top : left.Edge) :
    (disjointUnion left right).SerialAt
        (inlAtom left right atom)
        (inlEdge left right bottom) (inlEdge left right top) ↔
      left.SerialAt atom bottom top := by
  constructor
  · rintro ⟨hbottom, htop, hline⟩
    refine ⟨
      (disjointUnion_edgeAtAtomOnSide_inl_iff
        left right atom .bottom bottom).mp hbottom,
      (disjointUnion_edgeAtAtomOnSide_inl_iff
        left right atom .top top).mp htop,
      ?_⟩
    rw [disjointUnion_lineOfEdge_inl,
      disjointUnion_lineOfEdge_inl] at hline
    exact (inlLine left right).injective hline
  · exact disjointUnion_serialAt_inl left right

/-- Serial incidence between injected right data is reflected exactly. -/
@[simp]
theorem disjointUnion_serialAt_inr_iff
    (left right : RawIncidence) (atom : right.Atom)
    (bottom top : right.Edge) :
    (disjointUnion left right).SerialAt
        (inrAtom left right atom)
        (inrEdge left right bottom) (inrEdge left right top) ↔
      right.SerialAt atom bottom top := by
  constructor
  · rintro ⟨hbottom, htop, hline⟩
    refine ⟨
      (disjointUnion_edgeAtAtomOnSide_inr_iff
        left right atom .bottom bottom).mp hbottom,
      (disjointUnion_edgeAtAtomOnSide_inr_iff
        left right atom .top top).mp htop,
      ?_⟩
    rw [disjointUnion_lineOfEdge_inr,
      disjointUnion_lineOfEdge_inr] at hline
    exact (inrLine left right).injective hline
  · exact disjointUnion_serialAt_inr left right

/-- A directed O-serial step between injected left edges is exact. -/
@[simp]
theorem disjointUnion_oSerialNext_inl_iff
    (left right : RawIncidence) (lower upper : left.Edge) :
    (disjointUnion left right).OSerialNext
        (inlEdge left right lower) (inlEdge left right upper) ↔
      left.OSerialNext lower upper := by
  constructor
  · rintro ⟨atom, hkind, hserial⟩
    apply disjointUnion_atom_cases left right
      (fun atom =>
        (disjointUnion left right).atomKind atom = .O →
        (disjointUnion left right).SerialAt atom
          (inlEdge left right lower) (inlEdge left right upper) →
        left.OSerialNext lower upper)
    · intro source sourceKind sourceSerial
      refine ⟨source, ?_, ?_⟩
      · rw [disjointUnion_atomKind_inl] at sourceKind
        exact sourceKind
      · exact (disjointUnion_serialAt_inl_iff
          left right source lower upper).mp sourceSerial
    · intro source _ sourceSerial
      exact False.elim
        (not_disjointUnion_edgeAtAtomOnSide_inr_inl
          left right source .bottom lower sourceSerial.1)
    · exact hkind
    · exact hserial
  · rintro ⟨atom, hkind, hserial⟩
    refine ⟨inlAtom left right atom, ?_,
      disjointUnion_serialAt_inl left right hserial⟩
    rw [disjointUnion_atomKind_inl]
    exact hkind

/-- A directed O-serial step between injected right edges is exact. -/
@[simp]
theorem disjointUnion_oSerialNext_inr_iff
    (left right : RawIncidence) (lower upper : right.Edge) :
    (disjointUnion left right).OSerialNext
        (inrEdge left right lower) (inrEdge left right upper) ↔
      right.OSerialNext lower upper := by
  constructor
  · rintro ⟨atom, hkind, hserial⟩
    apply disjointUnion_atom_cases left right
      (fun atom =>
        (disjointUnion left right).atomKind atom = .O →
        (disjointUnion left right).SerialAt atom
          (inrEdge left right lower) (inrEdge left right upper) →
        right.OSerialNext lower upper)
    · intro source _ sourceSerial
      exact False.elim
        (not_disjointUnion_edgeAtAtomOnSide_inl_inr
          left right source .bottom lower sourceSerial.1)
    · intro source sourceKind sourceSerial
      refine ⟨source, ?_, ?_⟩
      · rw [disjointUnion_atomKind_inr] at sourceKind
        exact sourceKind
      · exact (disjointUnion_serialAt_inr_iff
          left right source lower upper).mp sourceSerial
    · exact hkind
    · exact hserial
  · rintro ⟨atom, hkind, hserial⟩
    refine ⟨inrAtom left right atom, ?_,
      disjointUnion_serialAt_inr left right hserial⟩
    rw [disjointUnion_atomKind_inr]
    exact hkind

/-- No directed O-serial step crosses from a left edge to a right edge. -/
theorem not_disjointUnion_oSerialNext_inl_inr
    (left right : RawIncidence) (lower : left.Edge) (upper : right.Edge) :
    ¬ (disjointUnion left right).OSerialNext
      (inlEdge left right lower) (inrEdge left right upper) := by
  rintro ⟨atom, _hkind, hserial⟩
  apply disjointUnion_atom_cases left right
    (fun atom =>
      (disjointUnion left right).SerialAt atom
        (inlEdge left right lower) (inrEdge left right upper) → False)
  · intro source sourceSerial
    exact not_disjointUnion_edgeAtAtomOnSide_inl_inr
      left right source .top upper sourceSerial.2.1
  · intro source sourceSerial
    exact not_disjointUnion_edgeAtAtomOnSide_inr_inl
      left right source .bottom lower sourceSerial.1
  · exact hserial

/-- No directed O-serial step crosses from a right edge to a left edge. -/
theorem not_disjointUnion_oSerialNext_inr_inl
    (left right : RawIncidence) (lower : right.Edge) (upper : left.Edge) :
    ¬ (disjointUnion left right).OSerialNext
      (inrEdge left right lower) (inlEdge left right upper) := by
  rintro ⟨atom, _hkind, hserial⟩
  apply disjointUnion_atom_cases left right
    (fun atom =>
      (disjointUnion left right).SerialAt atom
        (inrEdge left right lower) (inlEdge left right upper) → False)
  · intro source sourceSerial
    exact not_disjointUnion_edgeAtAtomOnSide_inl_inr
      left right source .bottom lower sourceSerial.1
  · intro source sourceSerial
    exact not_disjointUnion_edgeAtAtomOnSide_inr_inl
      left right source .top upper sourceSerial.2.1
  · exact hserial

/-- Unoriented O-serial adjacency between injected left edges is exact. -/
@[simp]
theorem disjointUnion_oSerialAdjacent_inl_iff
    (left right : RawIncidence) (first second : left.Edge) :
    (disjointUnion left right).OSerialAdjacent
        (inlEdge left right first) (inlEdge left right second) ↔
      left.OSerialAdjacent first second := by
  simp only [OSerialAdjacent, disjointUnion_oSerialNext_inl_iff]

/-- Unoriented O-serial adjacency between injected right edges is exact. -/
@[simp]
theorem disjointUnion_oSerialAdjacent_inr_iff
    (left right : RawIncidence) (first second : right.Edge) :
    (disjointUnion left right).OSerialAdjacent
        (inrEdge left right first) (inrEdge left right second) ↔
      right.OSerialAdjacent first second := by
  simp only [OSerialAdjacent, disjointUnion_oSerialNext_inr_iff]

/-- No unoriented O-serial adjacency crosses between the summands. -/
theorem not_disjointUnion_oSerialAdjacent_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ (disjointUnion left right).OSerialAdjacent
      (inlEdge left right first) (inrEdge left right second) := by
  intro hadjacent
  rcases hadjacent with hforward | hbackward
  · exact not_disjointUnion_oSerialNext_inl_inr
      left right first second hforward
  · exact not_disjointUnion_oSerialNext_inr_inl
      left right second first hbackward

/-- Deleted-cluster adjacency between injected left edges is exact. -/
@[simp]
theorem disjointUnion_deletedClusterAdjacent_inl_iff
    (left right : RawIncidence) (first second : left.Edge) :
    (disjointUnion left right).DeletedClusterAdjacent
        (inlEdge left right first) (inlEdge left right second) ↔
      left.DeletedClusterAdjacent first second := by
  constructor
  · intro hadjacent
    rcases hadjacent with hC | hO
    · rcases hC with
        ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
      apply disjointUnion_atom_cases left right
        (fun atom =>
          (disjointUnion left right).atomKind atom = .C →
          (disjointUnion left right).EdgeAtAtomOnSide atom firstSide
              (inlEdge left right first) →
          (disjointUnion left right).EdgeAtAtomOnSide atom secondSide
              (inlEdge left right second) →
          left.DeletedClusterAdjacent first second)
      · intro source sourceKind sourceFirst sourceSecond
        rw [disjointUnion_atomKind_inl] at sourceKind
        exact Or.inl ⟨source, firstSide, secondSide, sourceKind,
          (disjointUnion_edgeAtAtomOnSide_inl_iff
            left right source firstSide first).mp sourceFirst,
          (disjointUnion_edgeAtAtomOnSide_inl_iff
            left right source secondSide second).mp sourceSecond⟩
      · intro source _ sourceFirst _
        exact False.elim
          (not_disjointUnion_edgeAtAtomOnSide_inr_inl
            left right source firstSide first sourceFirst)
      · exact hkind
      · exact hfirst
      · exact hsecond
    · exact Or.inr
        ((disjointUnion_oSerialAdjacent_inl_iff
          left right first second).mp hO)
  · intro hadjacent
    rcases hadjacent with hC | hO
    · rcases hC with
        ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
      exact Or.inl ⟨inlAtom left right atom, firstSide, secondSide,
        by rw [disjointUnion_atomKind_inl]; exact hkind,
        disjointUnion_edgeAtAtomOnSide_inl left right hfirst,
        disjointUnion_edgeAtAtomOnSide_inl left right hsecond⟩
    · exact Or.inr
        ((disjointUnion_oSerialAdjacent_inl_iff
          left right first second).mpr hO)

/-- Deleted-cluster adjacency between injected right edges is exact. -/
@[simp]
theorem disjointUnion_deletedClusterAdjacent_inr_iff
    (left right : RawIncidence) (first second : right.Edge) :
    (disjointUnion left right).DeletedClusterAdjacent
        (inrEdge left right first) (inrEdge left right second) ↔
      right.DeletedClusterAdjacent first second := by
  constructor
  · intro hadjacent
    rcases hadjacent with hC | hO
    · rcases hC with
        ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
      apply disjointUnion_atom_cases left right
        (fun atom =>
          (disjointUnion left right).atomKind atom = .C →
          (disjointUnion left right).EdgeAtAtomOnSide atom firstSide
              (inrEdge left right first) →
          (disjointUnion left right).EdgeAtAtomOnSide atom secondSide
              (inrEdge left right second) →
          right.DeletedClusterAdjacent first second)
      · intro source _ sourceFirst _
        exact False.elim
          (not_disjointUnion_edgeAtAtomOnSide_inl_inr
            left right source firstSide first sourceFirst)
      · intro source sourceKind sourceFirst sourceSecond
        rw [disjointUnion_atomKind_inr] at sourceKind
        exact Or.inl ⟨source, firstSide, secondSide, sourceKind,
          (disjointUnion_edgeAtAtomOnSide_inr_iff
            left right source firstSide first).mp sourceFirst,
          (disjointUnion_edgeAtAtomOnSide_inr_iff
            left right source secondSide second).mp sourceSecond⟩
      · exact hkind
      · exact hfirst
      · exact hsecond
    · exact Or.inr
        ((disjointUnion_oSerialAdjacent_inr_iff
          left right first second).mp hO)
  · intro hadjacent
    rcases hadjacent with hC | hO
    · rcases hC with
        ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
      exact Or.inl ⟨inrAtom left right atom, firstSide, secondSide,
        by rw [disjointUnion_atomKind_inr]; exact hkind,
        disjointUnion_edgeAtAtomOnSide_inr left right hfirst,
        disjointUnion_edgeAtAtomOnSide_inr left right hsecond⟩
    · exact Or.inr
        ((disjointUnion_oSerialAdjacent_inr_iff
          left right first second).mpr hO)

/-- No deleted-cluster adjacency step crosses between the summands. -/
theorem not_disjointUnion_deletedClusterAdjacent_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ (disjointUnion left right).DeletedClusterAdjacent
      (inlEdge left right first) (inrEdge left right second) := by
  intro hadjacent
  rcases hadjacent with hC | hO
  · rcases hC with
      ⟨atom, firstSide, secondSide, _hkind, hfirst, hsecond⟩
    apply disjointUnion_atom_cases left right
      (fun atom =>
        (disjointUnion left right).EdgeAtAtomOnSide atom firstSide
            (inlEdge left right first) →
        (disjointUnion left right).EdgeAtAtomOnSide atom secondSide
            (inrEdge left right second) → False)
    · intro source _ sourceSecond
      exact not_disjointUnion_edgeAtAtomOnSide_inl_inr
        left right source secondSide second sourceSecond
    · intro source sourceFirst _
      exact not_disjointUnion_edgeAtAtomOnSide_inr_inl
        left right source firstSide first sourceFirst
    · exact hfirst
    · exact hsecond
  · exact not_disjointUnion_oSerialAdjacent_inl_inr
      left right first second hO

/-! ## Generated all-O-deleted connectivity -/

/-- Source-side deleted connectivity for two union edges.  Mixed summands
are assigned `False`, so this relation records both the unique summand and
the exact source deleted cluster. -/
def DisjointUnionSourceSameDeletedCluster (left right : RawIncidence)
    (first second : (disjointUnion left right).Edge) : Prop :=
  match (disjointUnionEdgeEquiv left right).symm first,
      (disjointUnionEdgeEquiv left right).symm second with
  | .inl sourceFirst, .inl sourceSecond =>
      left.SameDeletedCluster sourceFirst sourceSecond
  | .inr sourceFirst, .inr sourceSecond =>
      right.SameDeletedCluster sourceFirst sourceSecond
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

@[simp]
theorem disjointUnionSourceSameDeletedCluster_inl_inl
    (left right : RawIncidence) (first second : left.Edge) :
    DisjointUnionSourceSameDeletedCluster left right
        (inlEdge left right first) (inlEdge left right second) ↔
      left.SameDeletedCluster first second := by
  simp [DisjointUnionSourceSameDeletedCluster, inlEdge]

@[simp]
theorem disjointUnionSourceSameDeletedCluster_inr_inr
    (left right : RawIncidence) (first second : right.Edge) :
    DisjointUnionSourceSameDeletedCluster left right
        (inrEdge left right first) (inrEdge left right second) ↔
      right.SameDeletedCluster first second := by
  simp [DisjointUnionSourceSameDeletedCluster, inrEdge]

@[simp]
theorem not_disjointUnionSourceSameDeletedCluster_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ DisjointUnionSourceSameDeletedCluster left right
      (inlEdge left right first) (inrEdge left right second) := by
  simp [DisjointUnionSourceSameDeletedCluster, inlEdge, inrEdge]

@[simp]
theorem not_disjointUnionSourceSameDeletedCluster_inr_inl
    (left right : RawIncidence) (first : right.Edge) (second : left.Edge) :
    ¬ DisjointUnionSourceSameDeletedCluster left right
      (inrEdge left right first) (inlEdge left right second) := by
  simp [DisjointUnionSourceSameDeletedCluster, inlEdge, inrEdge]

/-- Source-side deleted connectivity is reflexive. -/
theorem disjointUnionSourceSameDeletedCluster_refl
    (left right : RawIncidence)
    (edge : (disjointUnion left right).Edge) :
    DisjointUnionSourceSameDeletedCluster left right edge edge := by
  apply disjointUnion_edge_cases left right
    (fun edge => DisjointUnionSourceSameDeletedCluster left right edge edge)
  · intro source
    exact (disjointUnionSourceSameDeletedCluster_inl_inl
      left right source source).mpr (Relation.EqvGen.refl _)
  · intro source
    exact (disjointUnionSourceSameDeletedCluster_inr_inr
      left right source source).mpr (Relation.EqvGen.refl _)

/-- Source-side deleted connectivity is symmetric. -/
theorem DisjointUnionSourceSameDeletedCluster.symm
    {left right : RawIncidence}
    {first second : (disjointUnion left right).Edge}
    (hsame : DisjointUnionSourceSameDeletedCluster
      left right first second) :
    DisjointUnionSourceSameDeletedCluster left right second first := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      DisjointUnionSourceSameDeletedCluster left right first second →
        DisjointUnionSourceSameDeletedCluster left right second first)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameDeletedCluster left right
            (inlEdge left right sourceFirst) second →
          DisjointUnionSourceSameDeletedCluster left right second
            (inlEdge left right sourceFirst))
    · intro sourceSecond h
      exact (disjointUnionSourceSameDeletedCluster_inl_inl
        left right sourceSecond sourceFirst).mpr
          (Relation.EqvGen.symm _ _
            ((disjointUnionSourceSameDeletedCluster_inl_inl
              left right sourceFirst sourceSecond).mp h))
    · intro _ h
      exact False.elim
        (not_disjointUnionSourceSameDeletedCluster_inl_inr
          left right sourceFirst _ h)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameDeletedCluster left right
            (inrEdge left right sourceFirst) second →
          DisjointUnionSourceSameDeletedCluster left right second
            (inrEdge left right sourceFirst))
    · intro _ h
      exact False.elim
        (not_disjointUnionSourceSameDeletedCluster_inr_inl
          left right sourceFirst _ h)
    · intro sourceSecond h
      exact (disjointUnionSourceSameDeletedCluster_inr_inr
        left right sourceSecond sourceFirst).mpr
          (Relation.EqvGen.symm _ _
            ((disjointUnionSourceSameDeletedCluster_inr_inr
              left right sourceFirst sourceSecond).mp h))
  · exact hsame

/-- Source-side deleted connectivity is transitive. -/
theorem DisjointUnionSourceSameDeletedCluster.trans
    {left right : RawIncidence}
    {first second third : (disjointUnion left right).Edge}
    (hfirst : DisjointUnionSourceSameDeletedCluster
      left right first second)
    (hsecond : DisjointUnionSourceSameDeletedCluster
      left right second third) :
    DisjointUnionSourceSameDeletedCluster left right first third := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      DisjointUnionSourceSameDeletedCluster left right first second →
      DisjointUnionSourceSameDeletedCluster left right second third →
        DisjointUnionSourceSameDeletedCluster left right first third)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameDeletedCluster left right
            (inlEdge left right sourceFirst) second →
        DisjointUnionSourceSameDeletedCluster left right second third →
          DisjointUnionSourceSameDeletedCluster left right
            (inlEdge left right sourceFirst) third)
    · intro sourceSecond hleft
      apply disjointUnion_edge_cases left right
        (fun third =>
          DisjointUnionSourceSameDeletedCluster left right
              (inlEdge left right sourceSecond) third →
            DisjointUnionSourceSameDeletedCluster left right
              (inlEdge left right sourceFirst) third)
      · intro sourceThird hright
        exact (disjointUnionSourceSameDeletedCluster_inl_inl
          left right sourceFirst sourceThird).mpr
            (Relation.EqvGen.trans _ _ _
              ((disjointUnionSourceSameDeletedCluster_inl_inl
                left right sourceFirst sourceSecond).mp hleft)
              ((disjointUnionSourceSameDeletedCluster_inl_inl
                left right sourceSecond sourceThird).mp hright))
      · intro _ hright
        exact False.elim
          (not_disjointUnionSourceSameDeletedCluster_inl_inr
            left right sourceSecond _ hright)
    · intro _ hleft _
      exact False.elim
        (not_disjointUnionSourceSameDeletedCluster_inl_inr
          left right sourceFirst _ hleft)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameDeletedCluster left right
            (inrEdge left right sourceFirst) second →
        DisjointUnionSourceSameDeletedCluster left right second third →
          DisjointUnionSourceSameDeletedCluster left right
            (inrEdge left right sourceFirst) third)
    · intro _ hleft _
      exact False.elim
        (not_disjointUnionSourceSameDeletedCluster_inr_inl
          left right sourceFirst _ hleft)
    · intro sourceSecond hleft
      apply disjointUnion_edge_cases left right
        (fun third =>
          DisjointUnionSourceSameDeletedCluster left right
              (inrEdge left right sourceSecond) third →
            DisjointUnionSourceSameDeletedCluster left right
              (inrEdge left right sourceFirst) third)
      · intro _ hright
        exact False.elim
          (not_disjointUnionSourceSameDeletedCluster_inr_inl
            left right sourceSecond _ hright)
      · intro sourceThird hright
        exact (disjointUnionSourceSameDeletedCluster_inr_inr
          left right sourceFirst sourceThird).mpr
            (Relation.EqvGen.trans _ _ _
              ((disjointUnionSourceSameDeletedCluster_inr_inr
                left right sourceFirst sourceSecond).mp hleft)
              ((disjointUnionSourceSameDeletedCluster_inr_inr
                left right sourceSecond sourceThird).mp hright))
  · exact hfirst
  · exact hsecond

/-- Every union deleted-adjacency step stays inside one source summand. -/
theorem disjointUnionSourceSameDeletedCluster_of_adjacent
    (left right : RawIncidence)
    {first second : (disjointUnion left right).Edge}
    (hadjacent : (disjointUnion left right).DeletedClusterAdjacent
      first second) :
    DisjointUnionSourceSameDeletedCluster left right first second := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      (disjointUnion left right).DeletedClusterAdjacent first second →
        DisjointUnionSourceSameDeletedCluster left right first second)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        (disjointUnion left right).DeletedClusterAdjacent
            (inlEdge left right sourceFirst) second →
          DisjointUnionSourceSameDeletedCluster left right
            (inlEdge left right sourceFirst) second)
    · intro sourceSecond h
      exact (disjointUnionSourceSameDeletedCluster_inl_inl
        left right sourceFirst sourceSecond).mpr
          (Relation.EqvGen.rel _ _
            ((disjointUnion_deletedClusterAdjacent_inl_iff
              left right sourceFirst sourceSecond).mp h))
    · intro sourceSecond h
      exact False.elim
        (not_disjointUnion_deletedClusterAdjacent_inl_inr
          left right sourceFirst sourceSecond h)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        (disjointUnion left right).DeletedClusterAdjacent
            (inrEdge left right sourceFirst) second →
          DisjointUnionSourceSameDeletedCluster left right
            (inrEdge left right sourceFirst) second)
    · intro sourceSecond h
      exact False.elim
        (not_disjointUnion_deletedClusterAdjacent_inl_inr
          left right sourceSecond sourceFirst
          ((disjointUnion left right).deletedClusterAdjacent_symm h))
    · intro sourceSecond h
      exact (disjointUnionSourceSameDeletedCluster_inr_inr
        left right sourceFirst sourceSecond).mpr
          (Relation.EqvGen.rel _ _
            ((disjointUnion_deletedClusterAdjacent_inr_iff
              left right sourceFirst sourceSecond).mp h))
  · exact hadjacent

/-- A deleted-connectivity path in the union never changes source summand. -/
theorem disjointUnionSourceSameDeletedCluster_of_same
    (left right : RawIncidence)
    {first second : (disjointUnion left right).Edge}
    (hsame : (disjointUnion left right).SameDeletedCluster first second) :
    DisjointUnionSourceSameDeletedCluster left right first second := by
  induction hsame with
  | rel first second hadjacent =>
      exact disjointUnionSourceSameDeletedCluster_of_adjacent
        left right hadjacent
  | refl edge =>
      exact disjointUnionSourceSameDeletedCluster_refl left right edge
  | symm first second _ ih => exact ih.symm
  | trans first second third _ _ ihFirst ihSecond =>
      exact ihFirst.trans ihSecond

/-- Left exact deleted connectivity is preserved by the union injection. -/
theorem sameDeletedCluster_disjointUnion_inl
    (left right : RawIncidence) {first second : left.Edge}
    (hsame : left.SameDeletedCluster first second) :
    (disjointUnion left right).SameDeletedCluster
      (inlEdge left right first) (inlEdge left right second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((disjointUnion_deletedClusterAdjacent_inl_iff
          left right first second).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Right exact deleted connectivity is preserved by the union injection. -/
theorem sameDeletedCluster_disjointUnion_inr
    (left right : RawIncidence) {first second : right.Edge}
    (hsame : right.SameDeletedCluster first second) :
    (disjointUnion left right).SameDeletedCluster
      (inrEdge left right first) (inrEdge left right second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((disjointUnion_deletedClusterAdjacent_inr_iff
          left right first second).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Deleted connectivity between left edges is preserved and reflected. -/
@[simp]
theorem disjointUnion_sameDeletedCluster_inl_iff
    (left right : RawIncidence) (first second : left.Edge) :
    (disjointUnion left right).SameDeletedCluster
        (inlEdge left right first) (inlEdge left right second) ↔
      left.SameDeletedCluster first second := by
  constructor
  · intro h
    exact (disjointUnionSourceSameDeletedCluster_inl_inl
      left right first second).mp
        (disjointUnionSourceSameDeletedCluster_of_same left right h)
  · exact sameDeletedCluster_disjointUnion_inl left right

/-- Deleted connectivity between right edges is preserved and reflected. -/
@[simp]
theorem disjointUnion_sameDeletedCluster_inr_iff
    (left right : RawIncidence) (first second : right.Edge) :
    (disjointUnion left right).SameDeletedCluster
        (inrEdge left right first) (inrEdge left right second) ↔
      right.SameDeletedCluster first second := by
  constructor
  · intro h
    exact (disjointUnionSourceSameDeletedCluster_inr_inr
      left right first second).mp
        (disjointUnionSourceSameDeletedCluster_of_same left right h)
  · exact sameDeletedCluster_disjointUnion_inr left right

/-- No all-O-deleted connectivity path crosses between the summands. -/
theorem not_disjointUnion_sameDeletedCluster_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ (disjointUnion left right).SameDeletedCluster
      (inlEdge left right first) (inrEdge left right second) := by
  intro hsame
  exact not_disjointUnionSourceSameDeletedCluster_inl_inr
    left right first second
      (disjointUnionSourceSameDeletedCluster_of_same left right hsame)

/-! ## Explicit quotient coproduct -/

/-- Injection of a left all-O-deleted cluster into the union cluster
carrier, defined on raw-edge representatives. -/
def disjointUnionDeletedClusterInl (left right : RawIncidence) :
    left.DeletedCluster → (disjointUnion left right).DeletedCluster :=
  Quotient.map (inlEdge left right) fun _ _ hsame =>
    sameDeletedCluster_disjointUnion_inl left right hsame

/-- Injection of a right all-O-deleted cluster into the union cluster
carrier, defined on raw-edge representatives. -/
def disjointUnionDeletedClusterInr (left right : RawIncidence) :
    right.DeletedCluster → (disjointUnion left right).DeletedCluster :=
  Quotient.map (inrEdge left right) fun _ _ hsame =>
    sameDeletedCluster_disjointUnion_inr left right hsame

@[simp]
theorem disjointUnionDeletedClusterInl_clusterOfEdge
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionDeletedClusterInl left right
        (left.deletedClusterOfEdge edge) =
      (disjointUnion left right).deletedClusterOfEdge
        (inlEdge left right edge) :=
  rfl

@[simp]
theorem disjointUnionDeletedClusterInr_clusterOfEdge
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionDeletedClusterInr left right
        (right.deletedClusterOfEdge edge) =
      (disjointUnion left right).deletedClusterOfEdge
        (inrEdge left right edge) :=
  rfl

/-- The left deleted-cluster injection is injective. -/
theorem disjointUnionDeletedClusterInl_injective
    (left right : RawIncidence) :
    Function.Injective (disjointUnionDeletedClusterInl left right) := by
  intro first second h
  refine Quotient.inductionOn first ?_ h
  intro firstEdge
  refine Quotient.inductionOn second ?_
  intro secondEdge hclusters
  apply Quotient.sound
  change (disjointUnion left right).deletedClusterOfEdge
      (inlEdge left right firstEdge) =
    (disjointUnion left right).deletedClusterOfEdge
      (inlEdge left right secondEdge) at hclusters
  exact (disjointUnion_sameDeletedCluster_inl_iff
    left right firstEdge secondEdge).mp
      ((disjointUnion left right).deletedClusterOfEdge_eq_iff
        (inlEdge left right firstEdge)
        (inlEdge left right secondEdge) |>.mp hclusters)

/-- The right deleted-cluster injection is injective. -/
theorem disjointUnionDeletedClusterInr_injective
    (left right : RawIncidence) :
    Function.Injective (disjointUnionDeletedClusterInr left right) := by
  intro first second h
  refine Quotient.inductionOn first ?_ h
  intro firstEdge
  refine Quotient.inductionOn second ?_
  intro secondEdge hclusters
  apply Quotient.sound
  change (disjointUnion left right).deletedClusterOfEdge
      (inrEdge left right firstEdge) =
    (disjointUnion left right).deletedClusterOfEdge
      (inrEdge left right secondEdge) at hclusters
  exact (disjointUnion_sameDeletedCluster_inr_iff
    left right firstEdge secondEdge).mp
      ((disjointUnion left right).deletedClusterOfEdge_eq_iff
        (inrEdge left right firstEdge)
        (inrEdge left right secondEdge) |>.mp hclusters)

/-- The two injected deleted-cluster images are disjoint. -/
theorem disjointUnionDeletedClusterInl_ne_inr
    (left right : RawIncidence) (leftCluster : left.DeletedCluster)
    (rightCluster : right.DeletedCluster) :
    disjointUnionDeletedClusterInl left right leftCluster ≠
      disjointUnionDeletedClusterInr left right rightCluster := by
  refine Quotient.inductionOn leftCluster ?_
  intro leftEdge
  refine Quotient.inductionOn rightCluster ?_
  intro rightEdge h
  change (disjointUnion left right).deletedClusterOfEdge
      (inlEdge left right leftEdge) =
    (disjointUnion left right).deletedClusterOfEdge
      (inrEdge left right rightEdge) at h
  exact not_disjointUnion_sameDeletedCluster_inl_inr
    left right leftEdge rightEdge
      ((disjointUnion left right).deletedClusterOfEdge_eq_iff
        (inlEdge left right leftEdge)
        (inrEdge left right rightEdge) |>.mp h)

/-- Recover the source summand and exact source deleted cluster of a union
cluster.  Quotient well-definedness is the no-crossing theorem above. -/
def disjointUnionDeletedClusterSource (left right : RawIncidence) :
    (disjointUnion left right).DeletedCluster →
      left.DeletedCluster ⊕ right.DeletedCluster :=
  Quotient.lift
    (fun edge =>
      match (disjointUnionEdgeEquiv left right).symm edge with
      | .inl source => .inl (left.deletedClusterOfEdge source)
      | .inr source => .inr (right.deletedClusterOfEdge source))
    (by
      intro first second hsame
      obtain ⟨firstSource, rfl⟩ :=
        (disjointUnionEdgeEquiv left right).surjective first
      obtain ⟨secondSource, rfl⟩ :=
        (disjointUnionEdgeEquiv left right).surjective second
      cases firstSource with
      | inl firstEdge =>
          cases secondSource with
          | inl secondEdge =>
              simp only [Equiv.symm_apply_apply]
              apply congrArg Sum.inl
              apply Quotient.sound
              exact (disjointUnion_sameDeletedCluster_inl_iff
                left right firstEdge secondEdge).mp hsame
          | inr secondEdge =>
              simp only [Equiv.symm_apply_apply]
              exact False.elim
                (not_disjointUnion_sameDeletedCluster_inl_inr
                  left right firstEdge secondEdge hsame)
      | inr firstEdge =>
          cases secondSource with
          | inl secondEdge =>
              simp only [Equiv.symm_apply_apply]
              exact False.elim
                (not_disjointUnion_sameDeletedCluster_inl_inr
                  left right secondEdge firstEdge
                  (Relation.EqvGen.symm _ _ hsame))
          | inr secondEdge =>
              simp only [Equiv.symm_apply_apply]
              apply congrArg Sum.inr
              apply Quotient.sound
              exact (disjointUnion_sameDeletedCluster_inr_iff
                left right firstEdge secondEdge).mp hsame)

@[simp]
theorem disjointUnionDeletedClusterSource_clusterOfEdge_inl
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionDeletedClusterSource left right
        ((disjointUnion left right).deletedClusterOfEdge
          (inlEdge left right edge)) =
      Sum.inl (left.deletedClusterOfEdge edge) := by
  change (match (disjointUnionEdgeEquiv left right).symm
      (disjointUnionEdgeEquiv left right (Sum.inl edge)) with
    | Sum.inl source => Sum.inl (left.deletedClusterOfEdge source)
    | Sum.inr source => Sum.inr (right.deletedClusterOfEdge source)) =
      Sum.inl (left.deletedClusterOfEdge edge)
  simp

@[simp]
theorem disjointUnionDeletedClusterSource_clusterOfEdge_inr
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionDeletedClusterSource left right
        ((disjointUnion left right).deletedClusterOfEdge
          (inrEdge left right edge)) =
      Sum.inr (right.deletedClusterOfEdge edge) := by
  change (match (disjointUnionEdgeEquiv left right).symm
      (disjointUnionEdgeEquiv left right (Sum.inr edge)) with
    | Sum.inl source => Sum.inl (left.deletedClusterOfEdge source)
    | Sum.inr source => Sum.inr (right.deletedClusterOfEdge source)) =
      Sum.inr (right.deletedClusterOfEdge edge)
  simp

/-- Exact all-O-deleted clusters of a binary incidence coproduct are the
sum of the exact deleted clusters of its two inputs. -/
def disjointUnionDeletedClusterEquiv (left right : RawIncidence) :
    left.DeletedCluster ⊕ right.DeletedCluster ≃
      (disjointUnion left right).DeletedCluster where
  toFun
    | .inl cluster => disjointUnionDeletedClusterInl left right cluster
    | .inr cluster => disjointUnionDeletedClusterInr left right cluster
  invFun := disjointUnionDeletedClusterSource left right
  left_inv cluster := by
    cases cluster with
    | inl cluster =>
        refine Quotient.inductionOn cluster ?_
        intro edge
        change disjointUnionDeletedClusterSource left right
            (disjointUnionDeletedClusterInl left right
              (left.deletedClusterOfEdge edge)) =
          Sum.inl (left.deletedClusterOfEdge edge)
        rw [disjointUnionDeletedClusterInl_clusterOfEdge,
          disjointUnionDeletedClusterSource_clusterOfEdge_inl]
    | inr cluster =>
        refine Quotient.inductionOn cluster ?_
        intro edge
        change disjointUnionDeletedClusterSource left right
            (disjointUnionDeletedClusterInr left right
              (right.deletedClusterOfEdge edge)) =
          Sum.inr (right.deletedClusterOfEdge edge)
        rw [disjointUnionDeletedClusterInr_clusterOfEdge,
          disjointUnionDeletedClusterSource_clusterOfEdge_inr]
  right_inv cluster := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    apply disjointUnion_edge_cases left right
      (fun edge =>
        (match disjointUnionDeletedClusterSource left right
            ((disjointUnion left right).deletedClusterOfEdge edge) with
          | .inl source =>
              disjointUnionDeletedClusterInl left right source
          | .inr source =>
              disjointUnionDeletedClusterInr left right source) =
        (disjointUnion left right).deletedClusterOfEdge edge)
    · intro source
      simp
    · intro source
      simp

@[simp]
theorem disjointUnionDeletedClusterEquiv_inl
    (left right : RawIncidence) (cluster : left.DeletedCluster) :
    disjointUnionDeletedClusterEquiv left right (.inl cluster) =
      disjointUnionDeletedClusterInl left right cluster :=
  rfl

@[simp]
theorem disjointUnionDeletedClusterEquiv_inr
    (left right : RawIncidence) (cluster : right.DeletedCluster) :
    disjointUnionDeletedClusterEquiv left right (.inr cluster) =
      disjointUnionDeletedClusterInr left right cluster :=
  rfl

@[simp]
theorem disjointUnionDeletedClusterEquiv_clusterOfEdge_inl
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionDeletedClusterEquiv left right
        (.inl (left.deletedClusterOfEdge edge)) =
      (disjointUnion left right).deletedClusterOfEdge
        (inlEdge left right edge) :=
  rfl

@[simp]
theorem disjointUnionDeletedClusterEquiv_clusterOfEdge_inr
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionDeletedClusterEquiv left right
        (.inr (right.deletedClusterOfEdge edge)) =
      (disjointUnion left right).deletedClusterOfEdge
        (inrEdge left right edge) :=
  rfl

end

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

/-! ## Retained C-atom coproduct -/

/-- Retained C-atoms of a raw disjoint union are exactly the sum of retained
C-atoms of its two inputs. -/
def disjointUnionCAtomEquiv (left right : RawIncidence) :
    left.CAtom ⊕ right.CAtom ≃ (disjointUnion left right).CAtom :=
  Equiv.ofBijective
    (fun source => match source with
      | .inl atom => ⟨inlAtom left right atom.1, by
          rw [disjointUnion_atomKind_inl]
          exact atom.2⟩
      | .inr atom => ⟨inrAtom left right atom.1, by
          rw [disjointUnion_atomKind_inr]
          exact atom.2⟩)
    ⟨by
      intro first second h
      cases first with
      | inl firstAtom =>
          cases second with
          | inl secondAtom =>
              apply congrArg Sum.inl
              apply Subtype.ext
              exact (inlAtom left right).injective
                (congrArg Subtype.val h)
          | inr secondAtom =>
              exact False.elim (inlAtom_ne_inrAtom left right
                firstAtom.1 secondAtom.1 (congrArg Subtype.val h))
      | inr firstAtom =>
          cases second with
          | inl secondAtom =>
              exact False.elim (inlAtom_ne_inrAtom left right
                secondAtom.1 firstAtom.1 (congrArg Subtype.val h).symm)
          | inr secondAtom =>
              apply congrArg Sum.inr
              apply Subtype.ext
              exact (inrAtom left right).injective
                (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (disjointUnionAtomEquiv left right).surjective target.1
      cases source with
      | inl atom =>
          have hkind : left.atomKind atom = .C := by
            have htarget := target.2
            rw [← hsource] at htarget
            change (disjointUnion left right).atomKind
              (inlAtom left right atom) = .C at htarget
            rw [disjointUnion_atomKind_inl] at htarget
            exact htarget
          refine ⟨.inl ⟨atom, hkind⟩, ?_⟩
          exact Subtype.ext hsource
      | inr atom =>
          have hkind : right.atomKind atom = .C := by
            have htarget := target.2
            rw [← hsource] at htarget
            change (disjointUnion left right).atomKind
              (inrAtom left right atom) = .C at htarget
            rw [disjointUnion_atomKind_inr] at htarget
            exact htarget
          refine ⟨.inr ⟨atom, hkind⟩, ?_⟩
          exact Subtype.ext hsource⟩

@[simp]
theorem disjointUnionCAtomEquiv_inl
    (left right : RawIncidence) (atom : left.CAtom) :
    (disjointUnionCAtomEquiv left right (.inl atom)).1 =
      inlAtom left right atom.1 :=
  rfl

@[simp]
theorem disjointUnionCAtomEquiv_inr
    (left right : RawIncidence) (atom : right.CAtom) :
    (disjointUnionCAtomEquiv left right (.inr atom)).1 =
      inrAtom left right atom.1 :=
  rfl

end

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Definition-5.7 exact-cluster carrier -/

/-- Exact cluster coproduct for the genuine one-layer labeled-molecule
union.  The label-disjointness proof selects the genuine labeled union but
does not alter the underlying raw quotient map. -/
def definition57OneLayerDisjointUnionExactClusterEquiv
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet) :
    Definition57ExactCluster left.molecule ⊕
        Definition57ExactCluster right.molecule ≃
      Definition57ExactCluster
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule :=
  RawIncidence.disjointUnionDeletedClusterEquiv
    left.molecule.data.incidence right.molecule.data.incidence

/-- Retained C-atoms of the genuine Definition-5.7 union, with the target
carrier stated at the one-layer wrapper rather than only at raw incidence. -/
def definition57OneLayerDisjointUnionCAtomEquiv
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet) :
    left.molecule.data.incidence.CAtom ⊕
        right.molecule.data.incidence.CAtom ≃
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data.incidence.CAtom :=
  RawIncidence.disjointUnionCAtomEquiv
    left.molecule.data.incidence right.molecule.data.incidence

@[simp]
theorem definition57OneLayerDisjointUnionCAtomEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (atom : left.molecule.data.incidence.CAtom) :
    (definition57OneLayerDisjointUnionCAtomEquiv
      left right labelsDisjoint (.inl atom)).1 =
      RawIncidence.inlAtom left.molecule.data.incidence
        right.molecule.data.incidence atom.1 :=
  rfl

@[simp]
theorem definition57OneLayerDisjointUnionCAtomEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (atom : right.molecule.data.incidence.CAtom) :
    (definition57OneLayerDisjointUnionCAtomEquiv
      left right labelsDisjoint (.inr atom)).1 =
      RawIncidence.inrAtom left.molecule.data.incidence
        right.molecule.data.incidence atom.1 :=
  rfl

/-- A source-left edge owner is sent to the owner of the literal injected
edge in the genuine union. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (edge : left.molecule.data.incidence.Edge) :
    definition57OneLayerDisjointUnionExactClusterEquiv
        left right labelsDisjoint
        (.inl (definition57ExactClusterOfEdge left.molecule edge)) =
      definition57ExactClusterOfEdge
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (RawIncidence.inlEdge left.molecule.data.incidence
          right.molecule.data.incidence edge) :=
  rfl

/-- A source-right edge owner is sent to the owner of the literal injected
edge in the genuine union. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (edge : right.molecule.data.incidence.Edge) :
    definition57OneLayerDisjointUnionExactClusterEquiv
        left right labelsDisjoint
        (.inr (definition57ExactClusterOfEdge right.molecule edge)) =
      definition57ExactClusterOfEdge
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (RawIncidence.inrEdge left.molecule.data.incidence
          right.molecule.data.incidence edge) :=
  rfl

end

end Boltzmann.HardSphere
namespace Boltzmann.Molecule.RawIncidence

/-! ## Atom-on-line transport -/

/-- Atom-on-line incidence between injected left carriers is exact. -/
@[simp]
theorem disjointUnion_atomOnLine_inl_iff
    (left right : RawIncidence) (atom : left.Atom) (line : left.Line) :
    (disjointUnion left right).AtomOnLine
        (inlAtom left right atom) (inlLine left right line) ↔
      left.AtomOnLine atom line := by
  constructor
  · intro h
    rcases atomOnLine_disjointUnion_cases left right h with hleft | hright
    · rcases hleft with
        ⟨sourceAtom, sourceLine, hatom, hline, hsource⟩
      have hatomSource : atom = sourceAtom :=
        (inlAtom left right).injective hatom
      have hlineSource : line = sourceLine :=
        (inlLine left right).injective hline
      simpa [hatomSource, hlineSource] using hsource
    · rcases hright with ⟨sourceAtom, _sourceLine, hatom, _hline, _⟩
      exact False.elim
        (inlAtom_ne_inrAtom left right atom sourceAtom hatom)
  · rintro ⟨port, hatom, hline⟩
    refine ⟨inlPort left right port, ?_, ?_⟩
    · rw [disjointUnion_portAtom_inl, hatom]
    · rw [disjointUnion_portEdge_inl,
        disjointUnion_lineOfEdge_inl, hline]

/-- Atom-on-line incidence between injected right carriers is exact. -/
@[simp]
theorem disjointUnion_atomOnLine_inr_iff
    (left right : RawIncidence) (atom : right.Atom) (line : right.Line) :
    (disjointUnion left right).AtomOnLine
        (inrAtom left right atom) (inrLine left right line) ↔
      right.AtomOnLine atom line := by
  constructor
  · intro h
    rcases atomOnLine_disjointUnion_cases left right h with hleft | hright
    · rcases hleft with ⟨sourceAtom, _sourceLine, hatom, _hline, _⟩
      exact False.elim
        (inlAtom_ne_inrAtom left right sourceAtom atom hatom.symm)
    · rcases hright with
        ⟨sourceAtom, sourceLine, hatom, hline, hsource⟩
      have hatomSource : atom = sourceAtom :=
        (inrAtom left right).injective hatom
      have hlineSource : line = sourceLine :=
        (inrLine left right).injective hline
      simpa [hatomSource, hlineSource] using hsource
  · rintro ⟨port, hatom, hline⟩
    refine ⟨inrPort left right port, ?_, ?_⟩
    · rw [disjointUnion_portAtom_inr, hatom]
    · rw [disjointUnion_portEdge_inr,
        disjointUnion_lineOfEdge_inr, hline]

end Boltzmann.Molecule.RawIncidence


namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Exact retained-C-atom fibers -/

/-- Membership in a mapped left cluster's retained-C-atom fiber is exact. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterCAtom_mem_inl_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (atom : left.molecule.data.incidence.CAtom) :
    definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint
        (.inl atom) ∈
      definition57ExactClusterCAtoms
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) ↔
      atom ∈ definition57ExactClusterCAtoms left.molecule cluster := by
  rw [definition57_mem_exactClusterCAtoms_iff,
    definition57_mem_exactClusterCAtoms_iff]
  constructor
  · rintro ⟨edge, side, howner, hincidence⟩
    apply RawIncidence.disjointUnion_edge_cases
      left.molecule.data.incidence right.molecule.data.incidence
      (fun edge =>
        definition57ExactClusterOfEdge
            (definition57OneLayerDisjointUnion
              left right labelsDisjoint).molecule edge =
              definition57OneLayerDisjointUnionExactClusterEquiv
                left right labelsDisjoint (.inl cluster) →
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data.incidence.EdgeAtAtomOnSide
            (definition57OneLayerDisjointUnionCAtomEquiv
              left right labelsDisjoint
              (.inl atom)).1 side edge →
        ∃ (sourceEdge : left.molecule.data.incidence.Edge)
            (sourceSide : Side),
          definition57ExactClusterOfEdge left.molecule sourceEdge = cluster ∧
            left.molecule.data.incidence.EdgeAtAtomOnSide
              atom.1 sourceSide sourceEdge)
    · intro sourceEdge sourceOwner sourceIncidence
      refine ⟨sourceEdge, side, ?_, ?_⟩
      · apply Sum.inl.inj
        apply (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint).injective
        rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
        exact sourceOwner
      · exact (RawIncidence.disjointUnion_edgeAtAtomOnSide_inl_iff
          left.molecule.data.incidence right.molecule.data.incidence
          atom.1 side sourceEdge).mp sourceIncidence
    · intro sourceEdge _ sourceIncidence
      exact False.elim
        (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inl_inr
          left.molecule.data.incidence right.molecule.data.incidence
          atom.1 side sourceEdge sourceIncidence)
    · exact howner
    · exact hincidence
  · rintro ⟨edge, side, howner, hincidence⟩
    refine ⟨RawIncidence.inlEdge left.molecule.data.incidence
      right.molecule.data.incidence edge, side, ?_, ?_⟩
    · rw [← definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl,
        howner]
    · exact RawIncidence.disjointUnion_edgeAtAtomOnSide_inl
        left.molecule.data.incidence right.molecule.data.incidence hincidence

/-- Membership in a mapped right cluster's retained-C-atom fiber is exact. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterCAtom_mem_inr_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (atom : right.molecule.data.incidence.CAtom) :
    definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint
        (.inr atom) ∈
      definition57ExactClusterCAtoms
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) ↔
      atom ∈ definition57ExactClusterCAtoms right.molecule cluster := by
  rw [definition57_mem_exactClusterCAtoms_iff,
    definition57_mem_exactClusterCAtoms_iff]
  constructor
  · rintro ⟨edge, side, howner, hincidence⟩
    apply RawIncidence.disjointUnion_edge_cases
      left.molecule.data.incidence right.molecule.data.incidence
      (fun edge =>
        definition57ExactClusterOfEdge
            (definition57OneLayerDisjointUnion
              left right labelsDisjoint).molecule edge =
              definition57OneLayerDisjointUnionExactClusterEquiv
                left right labelsDisjoint (.inr cluster) →
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data.incidence.EdgeAtAtomOnSide
            (definition57OneLayerDisjointUnionCAtomEquiv
              left right labelsDisjoint
              (.inr atom)).1 side edge →
        ∃ (sourceEdge : right.molecule.data.incidence.Edge)
            (sourceSide : Side),
          definition57ExactClusterOfEdge right.molecule sourceEdge = cluster ∧
            right.molecule.data.incidence.EdgeAtAtomOnSide
              atom.1 sourceSide sourceEdge)
    · intro sourceEdge _ sourceIncidence
      exact False.elim
        (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inr_inl
          left.molecule.data.incidence right.molecule.data.incidence
          atom.1 side sourceEdge sourceIncidence)
    · intro sourceEdge sourceOwner sourceIncidence
      refine ⟨sourceEdge, side, ?_, ?_⟩
      · apply Sum.inr.inj
        apply (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint).injective
        rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
        exact sourceOwner
      · exact (RawIncidence.disjointUnion_edgeAtAtomOnSide_inr_iff
          left.molecule.data.incidence right.molecule.data.incidence
          atom.1 side sourceEdge).mp sourceIncidence
    · exact howner
    · exact hincidence
  · rintro ⟨edge, side, howner, hincidence⟩
    refine ⟨RawIncidence.inrEdge left.molecule.data.incidence
      right.molecule.data.incidence edge, side, ?_, ?_⟩
    · rw [← definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr,
        howner]
    · exact RawIncidence.disjointUnion_edgeAtAtomOnSide_inr
        left.molecule.data.incidence right.molecule.data.incidence hincidence

/-- A right retained C-atom cannot belong to a mapped left exact cluster. -/
theorem definition57OneLayerDisjointUnionExactClusterCAtom_not_mem_inr_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (atom : right.molecule.data.incidence.CAtom) :
    definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint
        (.inr atom) ∉
      definition57ExactClusterCAtoms
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) := by
  rw [definition57_mem_exactClusterCAtoms_iff]
  rintro ⟨edge, side, howner, hincidence⟩
  apply RawIncidence.disjointUnion_edge_cases
    left.molecule.data.incidence right.molecule.data.incidence
    (fun edge =>
      definition57ExactClusterOfEdge
          (definition57OneLayerDisjointUnion
            left right labelsDisjoint).molecule edge =
            definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint (.inl cluster) →
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data.incidence.EdgeAtAtomOnSide
          (definition57OneLayerDisjointUnionCAtomEquiv
            left right labelsDisjoint
            (.inr atom)).1 side edge → False)
  · intro sourceEdge _ sourceIncidence
    exact RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inr_inl
      left.molecule.data.incidence right.molecule.data.incidence
      atom.1 side sourceEdge sourceIncidence
  · intro sourceEdge sourceOwner _
    have hsource :
        Sum.inr (definition57ExactClusterOfEdge right.molecule sourceEdge) =
          Sum.inl cluster := by
      apply (definition57OneLayerDisjointUnionExactClusterEquiv
        left right labelsDisjoint).injective
      rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
      exact sourceOwner
    exact Sum.inr_ne_inl hsource
  · exact howner
  · exact hincidence

/-- A left retained C-atom cannot belong to a mapped right exact cluster. -/
theorem definition57OneLayerDisjointUnionExactClusterCAtom_not_mem_inl_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (atom : left.molecule.data.incidence.CAtom) :
    definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint
        (.inl atom) ∉
      definition57ExactClusterCAtoms
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) := by
  rw [definition57_mem_exactClusterCAtoms_iff]
  rintro ⟨edge, side, howner, hincidence⟩
  apply RawIncidence.disjointUnion_edge_cases
    left.molecule.data.incidence right.molecule.data.incidence
    (fun edge =>
      definition57ExactClusterOfEdge
          (definition57OneLayerDisjointUnion
            left right labelsDisjoint).molecule edge =
            definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint (.inr cluster) →
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data.incidence.EdgeAtAtomOnSide
          (definition57OneLayerDisjointUnionCAtomEquiv
            left right labelsDisjoint
            (.inl atom)).1 side edge → False)
  · intro sourceEdge sourceOwner _
    have hsource :
        Sum.inl (definition57ExactClusterOfEdge left.molecule sourceEdge) =
          Sum.inr cluster := by
      apply (definition57OneLayerDisjointUnionExactClusterEquiv
        left right labelsDisjoint).injective
      rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
      exact sourceOwner
    exact Sum.inl_ne_inr hsource
  · intro sourceEdge _ sourceIncidence
    exact RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inl_inr
      left.molecule.data.incidence right.molecule.data.incidence
      atom.1 side sourceEdge sourceIncidence
  · exact howner
  · exact hincidence

end

end Boltzmann.HardSphere
namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Retained-C-atom fiber equivalences -/

/-- The retained-C-atom fiber of a left exact cluster is exactly the fiber
of its mapped union cluster. -/
def definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule) :
    Definition57ExactClusterCAtom left.molecule cluster ≃
      Definition57ExactClusterCAtom
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  Equiv.ofBijective
    (fun atom => ⟨
      definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint (.inl atom.1),
      (definition57OneLayerDisjointUnionExactClusterCAtom_mem_inl_iff
        left right labelsDisjoint cluster atom.1).mpr atom.2⟩)
    ⟨by
      intro first second h
      apply Subtype.ext
      apply Sum.inl.inj
      apply (definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint).injective
      exact congrArg Subtype.val h,
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (definition57OneLayerDisjointUnionCAtomEquiv
          left right labelsDisjoint).surjective target.1
      cases source with
      | inl atom =>
          have hmapped : definition57OneLayerDisjointUnionCAtomEquiv
              left right labelsDisjoint (.inl atom) ∈
              definition57ExactClusterCAtoms
                (definition57OneLayerDisjointUnion
                  left right labelsDisjoint).molecule
                (definition57OneLayerDisjointUnionExactClusterEquiv
                  left right labelsDisjoint (.inl cluster)) := by
            rw [hsource]
            exact target.2
          refine ⟨⟨atom,
            (definition57OneLayerDisjointUnionExactClusterCAtom_mem_inl_iff
              left right labelsDisjoint cluster atom).mp hmapped⟩, ?_⟩
          exact Subtype.ext hsource
      | inr atom =>
          have hmapped : definition57OneLayerDisjointUnionCAtomEquiv
              left right labelsDisjoint (.inr atom) ∈
              definition57ExactClusterCAtoms
                (definition57OneLayerDisjointUnion
                  left right labelsDisjoint).molecule
                (definition57OneLayerDisjointUnionExactClusterEquiv
                  left right labelsDisjoint (.inl cluster)) := by
            rw [hsource]
            exact target.2
          exact False.elim
            (definition57OneLayerDisjointUnionExactClusterCAtom_not_mem_inr_inl
              left right labelsDisjoint cluster atom hmapped)⟩

/-- The retained-C-atom fiber of a right exact cluster is exactly the fiber
of its mapped union cluster. -/
def definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule) :
    Definition57ExactClusterCAtom right.molecule cluster ≃
      Definition57ExactClusterCAtom
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  Equiv.ofBijective
    (fun atom => ⟨
      definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint (.inr atom.1),
      (definition57OneLayerDisjointUnionExactClusterCAtom_mem_inr_iff
        left right labelsDisjoint cluster atom.1).mpr atom.2⟩)
    ⟨by
      intro first second h
      apply Subtype.ext
      apply Sum.inr.inj
      apply (definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint).injective
      exact congrArg Subtype.val h,
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (definition57OneLayerDisjointUnionCAtomEquiv
          left right labelsDisjoint).surjective target.1
      cases source with
      | inl atom =>
          have hmapped : definition57OneLayerDisjointUnionCAtomEquiv
              left right labelsDisjoint (.inl atom) ∈
              definition57ExactClusterCAtoms
                (definition57OneLayerDisjointUnion
                  left right labelsDisjoint).molecule
                (definition57OneLayerDisjointUnionExactClusterEquiv
                  left right labelsDisjoint (.inr cluster)) := by
            rw [hsource]
            exact target.2
          exact False.elim
            (definition57OneLayerDisjointUnionExactClusterCAtom_not_mem_inl_inr
              left right labelsDisjoint cluster atom hmapped)
      | inr atom =>
          have hmapped : definition57OneLayerDisjointUnionCAtomEquiv
              left right labelsDisjoint (.inr atom) ∈
              definition57ExactClusterCAtoms
                (definition57OneLayerDisjointUnion
                  left right labelsDisjoint).molecule
                (definition57OneLayerDisjointUnionExactClusterEquiv
                  left right labelsDisjoint (.inr cluster)) := by
            rw [hsource]
            exact target.2
          refine ⟨⟨atom,
            (definition57OneLayerDisjointUnionExactClusterCAtom_mem_inr_iff
              left right labelsDisjoint cluster atom).mp hmapped⟩, ?_⟩
          exact Subtype.ext hsource⟩

@[simp]
theorem definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inl_apply
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (atom : Definition57ExactClusterCAtom left.molecule cluster) :
    (definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inl
      left right labelsDisjoint cluster atom).1 =
      definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint (.inl atom.1) :=
  rfl

@[simp]
theorem definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inr_apply
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (atom : Definition57ExactClusterCAtom right.molecule cluster) :
    (definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inr
      left right labelsDisjoint cluster atom).1 =
      definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint (.inr atom.1) :=
  rfl

/-- The C-atom-equivalence part of a left reconstruction transports to the
mapped union cluster without an additional premise. -/
def definition57OneLayerDisjointUnionReconstructionCAtomEquiv_inl
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed) :
    reconstructed.data.incidence.CAtom ≃
      Definition57ExactClusterCAtom
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  realizes.cAtomEquiv.trans
    (definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inl
      left right labelsDisjoint cluster)

/-- The C-atom-equivalence part of a right reconstruction transports to the
mapped union cluster without an additional premise. -/
def definition57OneLayerDisjointUnionReconstructionCAtomEquiv_inr
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed) :
    reconstructed.data.incidence.CAtom ≃
      Definition57ExactClusterCAtom
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  realizes.cAtomEquiv.trans
    (definition57OneLayerDisjointUnionExactClusterCAtomEquiv_inr
      left right labelsDisjoint cluster)

end

end Boltzmann.HardSphere

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The inverse exact-cluster bridge recovers a left edge owner. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_symm_edge_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (edge : left.molecule.data.incidence.Edge) :
    (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint).symm
        (definition57ExactClusterOfEdge
          (definition57OneLayerDisjointUnion
            left right labelsDisjoint).molecule
          (RawIncidence.inlEdge left.molecule.data.incidence
            right.molecule.data.incidence edge)) =
      .inl (definition57ExactClusterOfEdge left.molecule edge) := by
  rw [← definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
  exact (definition57OneLayerDisjointUnionExactClusterEquiv
    left right labelsDisjoint).symm_apply_apply _

/-- The inverse exact-cluster bridge recovers a right edge owner. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_symm_edge_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (edge : right.molecule.data.incidence.Edge) :
    (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint).symm
        (definition57ExactClusterOfEdge
          (definition57OneLayerDisjointUnion
            left right labelsDisjoint).molecule
          (RawIncidence.inrEdge left.molecule.data.incidence
            right.molecule.data.incidence edge)) =
      .inr (definition57ExactClusterOfEdge right.molecule edge) := by
  rw [← definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
  exact (definition57OneLayerDisjointUnionExactClusterEquiv
    left right labelsDisjoint).symm_apply_apply _

/-- Exact particle-line cluster ownership commutes with the left line
injection. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_line_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (line : left.molecule.data.incidence.Line) :
    definition57OneLayerDisjointUnionExactClusterEquiv
        left right labelsDisjoint
        (.inl (definition57ExactClusterOfLine left.molecule line)) =
      definition57ExactClusterOfLine
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionLineEquiv
          left right labelsDisjoint (.inl line)) := by
  let bottom := left.molecule.wellFormed.lineEndWellFormed.bottomEndOf line
  change definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint
        (.inl (definition57ExactClusterOfEdge left.molecule bottom.1)) = _
  rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
  apply definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
  change (RawIncidence.disjointUnion left.molecule.data.incidence
      right.molecule.data.incidence).lineOfEdge
        (RawIncidence.inlEdge left.molecule.data.incidence
          right.molecule.data.incidence bottom.1) =
      RawIncidence.inlLine left.molecule.data.incidence
        right.molecule.data.incidence line
  rw [RawIncidence.disjointUnion_lineOfEdge_inl]
  exact congrArg (RawIncidence.inlLine left.molecule.data.incidence
    right.molecule.data.incidence)
      (left.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line)

/-- Exact particle-line cluster ownership commutes with the right line
injection. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_line_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (line : right.molecule.data.incidence.Line) :
    definition57OneLayerDisjointUnionExactClusterEquiv
        left right labelsDisjoint
        (.inr (definition57ExactClusterOfLine right.molecule line)) =
      definition57ExactClusterOfLine
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule
        (definition57OneLayerDisjointUnionLineEquiv
          left right labelsDisjoint (.inr line)) := by
  let bottom := right.molecule.wellFormed.lineEndWellFormed.bottomEndOf line
  change definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint
        (.inr (definition57ExactClusterOfEdge right.molecule bottom.1)) = _
  rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
  apply definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
  change (RawIncidence.disjointUnion left.molecule.data.incidence
      right.molecule.data.incidence).lineOfEdge
        (RawIncidence.inrEdge left.molecule.data.incidence
          right.molecule.data.incidence bottom.1) =
      RawIncidence.inrLine left.molecule.data.incidence
        right.molecule.data.incidence line
  rw [RawIncidence.disjointUnion_lineOfEdge_inr]
  exact congrArg (RawIncidence.inrLine left.molecule.data.incidence
    right.molecule.data.incidence)
      (right.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line)

/-- The inverse cluster bridge recovers a left line's exact owner. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_symm_line_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (line : left.molecule.data.incidence.Line) :
    (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint).symm
        (definition57ExactClusterOfLine
          (definition57OneLayerDisjointUnion
            left right labelsDisjoint).molecule
          (definition57OneLayerDisjointUnionLineEquiv
            left right labelsDisjoint (.inl line))) =
      .inl (definition57ExactClusterOfLine left.molecule line) := by
  rw [← definition57OneLayerDisjointUnionExactClusterEquiv_line_inl]
  exact (definition57OneLayerDisjointUnionExactClusterEquiv
    left right labelsDisjoint).symm_apply_apply _

/-- The inverse cluster bridge recovers a right line's exact owner. -/
@[simp]
theorem definition57OneLayerDisjointUnionExactClusterEquiv_symm_line_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (line : right.molecule.data.incidence.Line) :
    (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint).symm
        (definition57ExactClusterOfLine
          (definition57OneLayerDisjointUnion
            left right labelsDisjoint).molecule
          (definition57OneLayerDisjointUnionLineEquiv
            left right labelsDisjoint (.inr line))) =
      .inr (definition57ExactClusterOfLine right.molecule line) := by
  rw [← definition57OneLayerDisjointUnionExactClusterEquiv_line_inr]
  exact (definition57OneLayerDisjointUnionExactClusterEquiv
    left right labelsDisjoint).symm_apply_apply _

/-! ## Exact particle-line fibers -/

/-- The particle-line fiber of a left exact cluster is exactly the
particle-line fiber of its image union cluster. -/
def definition57OneLayerDisjointUnionExactClusterLineEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule) :
    Definition57ExactClusterLine left cluster ≃
      Definition57ExactClusterLine
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  Equiv.ofBijective
    (fun line => ⟨
      definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint (.inl line.1), by
      rw [← definition57OneLayerDisjointUnionExactClusterEquiv_line_inl,
        line.2]⟩)
    ⟨by
      intro first second h
      apply Subtype.ext
      apply Sum.inl.inj
      apply (definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint).injective
      exact congrArg Subtype.val h,
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (definition57OneLayerDisjointUnionLineEquiv
          left right labelsDisjoint).surjective target.1
      cases source with
      | inl line =>
          have howner := target.2
          rw [← hsource,
            ← definition57OneLayerDisjointUnionExactClusterEquiv_line_inl]
            at howner
          have hsourceOwner :=
            (definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint).injective howner
          refine ⟨⟨line, Sum.inl.inj hsourceOwner⟩, ?_⟩
          exact Subtype.ext hsource
      | inr line =>
          have howner := target.2
          rw [← hsource,
            ← definition57OneLayerDisjointUnionExactClusterEquiv_line_inr]
            at howner
          have hsourceOwner :=
            (definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint).injective howner
          exact False.elim (Sum.inr_ne_inl hsourceOwner)⟩

/-- The particle-line fiber of a right exact cluster is exactly the
particle-line fiber of its image union cluster. -/
def definition57OneLayerDisjointUnionExactClusterLineEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule) :
    Definition57ExactClusterLine right cluster ≃
      Definition57ExactClusterLine
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  Equiv.ofBijective
    (fun line => ⟨
      definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint (.inr line.1), by
      rw [← definition57OneLayerDisjointUnionExactClusterEquiv_line_inr,
        line.2]⟩)
    ⟨by
      intro first second h
      apply Subtype.ext
      apply Sum.inr.inj
      apply (definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint).injective
      exact congrArg Subtype.val h,
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (definition57OneLayerDisjointUnionLineEquiv
          left right labelsDisjoint).surjective target.1
      cases source with
      | inl line =>
          have howner := target.2
          rw [← hsource,
            ← definition57OneLayerDisjointUnionExactClusterEquiv_line_inl]
            at howner
          have hsourceOwner :=
            (definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint).injective howner
          exact False.elim (Sum.inl_ne_inr hsourceOwner)
      | inr line =>
          have howner := target.2
          rw [← hsource,
            ← definition57OneLayerDisjointUnionExactClusterEquiv_line_inr]
            at howner
          have hsourceOwner :=
            (definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint).injective howner
          refine ⟨⟨line, Sum.inr.inj hsourceOwner⟩, ?_⟩
          exact Subtype.ext hsource⟩

@[simp]
theorem definition57OneLayerDisjointUnionExactClusterLineEquiv_inl_apply
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (line : Definition57ExactClusterLine left cluster) :
    (definition57OneLayerDisjointUnionExactClusterLineEquiv_inl
      left right labelsDisjoint cluster line).1 =
      definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint (.inl line.1) :=
  rfl

@[simp]
theorem definition57OneLayerDisjointUnionExactClusterLineEquiv_inr_apply
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (line : Definition57ExactClusterLine right cluster) :
    (definition57OneLayerDisjointUnionExactClusterLineEquiv_inr
      left right labelsDisjoint cluster line).1 =
      definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint (.inr line.1) :=
  rfl

/-! ## Literal reuse of source reconstructed molecules -/

/-- Select a standalone reconstructed cluster molecule for a union cluster
by first recovering its unique source cluster.  This is a literal selector;
it does not by itself construct the large reconstruction witness required by
`Definition57ExactClusterReconstructionFamily`. -/
def definition57OneLayerDisjointUnionReconstructedClusterMolecule
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftClusters :
      Definition57ExactClusterReconstructionFamily N ell left)
    (rightClusters :
      Definition57ExactClusterReconstructionFamily N ell right)
    (cluster : Definition57ExactCluster
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule) :
    Definition53OneLayerCMolecule N ell :=
  match (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint).symm cluster with
  | .inl source => leftClusters.molecule source
  | .inr source => rightClusters.molecule source

/-- On a mapped left cluster, the recovered reconstructed molecule is
literally the stored left reconstructed molecule. -/
@[simp]
theorem definition57OneLayerDisjointUnionReconstructedClusterMolecule_inl
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftClusters :
      Definition57ExactClusterReconstructionFamily N ell left)
    (rightClusters :
      Definition57ExactClusterReconstructionFamily N ell right)
    (cluster : Definition57ExactCluster left.molecule) :
    definition57OneLayerDisjointUnionReconstructedClusterMolecule
        left right labelsDisjoint leftClusters rightClusters
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) =
      leftClusters.molecule cluster := by
  simp [definition57OneLayerDisjointUnionReconstructedClusterMolecule]

/-- On a mapped right cluster, the recovered reconstructed molecule is
literally the stored right reconstructed molecule. -/
@[simp]
theorem definition57OneLayerDisjointUnionReconstructedClusterMolecule_inr
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftClusters :
      Definition57ExactClusterReconstructionFamily N ell left)
    (rightClusters :
      Definition57ExactClusterReconstructionFamily N ell right)
    (cluster : Definition57ExactCluster right.molecule) :
    definition57OneLayerDisjointUnionReconstructedClusterMolecule
        left right labelsDisjoint leftClusters rightClusters
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) =
      rightClusters.molecule cluster := by
  simp [definition57OneLayerDisjointUnionReconstructedClusterMolecule]

/-- Composing the recovered-molecule selector with the exact cluster
coproduct is literally the source-side dependent case split.  This is the
function-level equality required by the cluster-product reindexing; it does
not assert that the selector already carries union reconstruction evidence. -/
theorem definition57OneLayerDisjointUnionReconstructedClusterMolecule_comp
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftClusters :
      Definition57ExactClusterReconstructionFamily N ell left)
    (rightClusters :
      Definition57ExactClusterReconstructionFamily N ell right) :
    (fun source =>
      definition57OneLayerDisjointUnionReconstructedClusterMolecule
        left right labelsDisjoint leftClusters rightClusters
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint source)) =
      Sum.elim leftClusters.molecule rightClusters.molecule := by
  funext source
  cases source with
  | inl cluster =>
      exact definition57OneLayerDisjointUnionReconstructedClusterMolecule_inl
        left right labelsDisjoint leftClusters rightClusters cluster
  | inr cluster =>
      exact definition57OneLayerDisjointUnionReconstructedClusterMolecule_inr
        left right labelsDisjoint leftClusters rightClusters cluster

/-- The line-equivalence part of a left reconstruction transports to the
mapped union cluster without any additional assumption. -/
def definition57OneLayerDisjointUnionReconstructionLineEquiv_inl
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed) :
    reconstructed.data.incidence.Line ≃
      Definition57ExactClusterLine
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  realizes.lineEquiv.trans
    (definition57OneLayerDisjointUnionExactClusterLineEquiv_inl
      left right labelsDisjoint cluster)

/-- The line-equivalence part of a right reconstruction transports to the
mapped union cluster without any additional assumption. -/
def definition57OneLayerDisjointUnionReconstructionLineEquiv_inr
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed) :
    reconstructed.data.incidence.Line ≃
      Definition57ExactClusterLine
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  realizes.lineEquiv.trans
    (definition57OneLayerDisjointUnionExactClusterLineEquiv_inr
      left right labelsDisjoint cluster)

/-- The transported left line equivalence preserves the actual particle
label required by a cluster reconstruction. -/
theorem definition57OneLayerDisjointUnionReconstructionLineEquiv_inl_label
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed)
    (line : reconstructed.data.incidence.Line) :
    (reconstructed.particleLabel line).1 =
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.labels
        ((definition57OneLayerDisjointUnionReconstructionLineEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes line).1) := by
  calc
    (reconstructed.particleLabel line).1 =
        left.molecule.labels (realizes.lineEquiv line).1 :=
      realizes.label_eq line
    _ = (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.labels
        (RawIncidence.inlLine left.molecule.data.incidence
          right.molecule.data.incidence (realizes.lineEquiv line).1) := by
      symm
      exact LabeledMolecule.disjointUnion_label_inl
        left.molecule right.molecule
          (definition57OneLayerDisjointUnion_bounds_eq left right)
          labelsDisjoint (realizes.lineEquiv line).1
    _ = _ := by
      rfl

/-- The transported right line equivalence preserves the actual particle
label required by a cluster reconstruction. -/
theorem definition57OneLayerDisjointUnionReconstructionLineEquiv_inr_label
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed)
    (line : reconstructed.data.incidence.Line) :
    (reconstructed.particleLabel line).1 =
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.labels
        ((definition57OneLayerDisjointUnionReconstructionLineEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes line).1) := by
  calc
    (reconstructed.particleLabel line).1 =
        right.molecule.labels (realizes.lineEquiv line).1 :=
      realizes.label_eq line
    _ = (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.labels
        (RawIncidence.inrLine left.molecule.data.incidence
          right.molecule.data.incidence (realizes.lineEquiv line).1) := by
      symm
      exact LabeledMolecule.disjointUnion_label_inr
        left.molecule right.molecule
          (definition57OneLayerDisjointUnion_bounds_eq left right)
          labelsDisjoint (realizes.lineEquiv line).1
    _ = _ := by
      rfl

/-- The transported left C-atom and line equivalences preserve the actual
atom-on-line clause of the reconstruction witness. -/
theorem definition57OneLayerDisjointUnionReconstruction_atomOnLine_inl_iff
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed)
    (atom : reconstructed.data.incidence.CAtom)
    (line : reconstructed.data.incidence.Line) :
    (definition57OneLayerDisjointUnion
      left right labelsDisjoint).molecule.data.incidence.AtomOnLine
        ((definition57OneLayerDisjointUnionReconstructionCAtomEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes atom).1.1)
        ((definition57OneLayerDisjointUnionReconstructionLineEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes line).1) ↔
      reconstructed.data.incidence.AtomOnLine atom.1 line := by
  change (RawIncidence.disjointUnion left.molecule.data.incidence
      right.molecule.data.incidence).AtomOnLine
        (RawIncidence.inlAtom left.molecule.data.incidence
          right.molecule.data.incidence (realizes.cAtomEquiv atom).1.1)
        (RawIncidence.inlLine left.molecule.data.incidence
          right.molecule.data.incidence (realizes.lineEquiv line).1) ↔ _
  rw [RawIncidence.disjointUnion_atomOnLine_inl_iff]
  exact (realizes.atomOnLine_iff atom line).symm

/-- The transported right C-atom and line equivalences preserve the actual
atom-on-line clause of the reconstruction witness. -/
theorem definition57OneLayerDisjointUnionReconstruction_atomOnLine_inr_iff
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed)
    (atom : reconstructed.data.incidence.CAtom)
    (line : reconstructed.data.incidence.Line) :
    (definition57OneLayerDisjointUnion
      left right labelsDisjoint).molecule.data.incidence.AtomOnLine
        ((definition57OneLayerDisjointUnionReconstructionCAtomEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes atom).1.1)
        ((definition57OneLayerDisjointUnionReconstructionLineEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes line).1) ↔
      reconstructed.data.incidence.AtomOnLine atom.1 line := by
  change (RawIncidence.disjointUnion left.molecule.data.incidence
      right.molecule.data.incidence).AtomOnLine
        (RawIncidence.inrAtom left.molecule.data.incidence
          right.molecule.data.incidence (realizes.cAtomEquiv atom).1.1)
        (RawIncidence.inrLine left.molecule.data.incidence
          right.molecule.data.incidence (realizes.lineEquiv line).1) ↔ _
  rw [RawIncidence.disjointUnion_atomOnLine_inr_iff]
  exact (realizes.atomOnLine_iff atom line).symm

/-!
This module deliberately stops before a full
`Definition57ExactClusterReconstructionFamily`.  A downstream
disjoint-union O-deletion module supplies the ambient `globalDeletion`;
deleted-edge/oriented-segment and reconstruction coherence remain separate.
The cluster, line, C-atom, label, and atom-on-line results above do not by
themselves supply those remaining data.
-/

end

end Boltzmann.HardSphere
