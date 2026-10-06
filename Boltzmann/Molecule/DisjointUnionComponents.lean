module

public import Boltzmann.Molecule.ComponentRestrictionWellFormed
public import Boltzmann.Molecule.DeletedClusterGraph
public import Boltzmann.Molecule.DisjointUnion

/-!
# Complete components of a molecule disjoint union

The finite-carrier coproduct of two raw incidence structures has no atom
incidence between its summands.  Consequently its complete edge-incidence
components are exactly the complete components of the left input together
with those of the right input.

This file proves that statement directly at the generated connectivity
relation and constructs the resulting component equivalence.  It does not
assert that a disjoint union belongs to any created-molecule target class.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-! ## Reflection of local incidence -/

/-- A left edge is incident to a left atom in the union exactly when the
corresponding source edge is incident to the source atom. -/
@[simp] theorem disjointUnion_edgeAtAtomOnSide_inl_iff
    (left right : RawIncidence) (atom : left.Atom) (side : Side)
    (edge : left.Edge) :
    (disjointUnion left right).EdgeAtAtomOnSide
        (inlAtom left right atom) side (inlEdge left right edge) ↔
      left.EdgeAtAtomOnSide atom side edge := by
  constructor
  · intro h
    rw [(disjointUnion left right).edgeAtAtomOnSide_iff] at h
    rcases h with ⟨port, hAtom, hSide, hEdge⟩
    apply disjointUnion_port_cases left right
      (fun port =>
        (disjointUnion left right).portAtom port = inlAtom left right atom →
        (disjointUnion left right).portSide port = side →
        (disjointUnion left right).portEdge port = inlEdge left right edge →
        left.EdgeAtAtomOnSide atom side edge)
    · intro source sourceAtom sourceSide sourceEdge
      rw [disjointUnion_portAtom_inl] at sourceAtom
      rw [disjointUnion_portSide_inl] at sourceSide
      rw [disjointUnion_portEdge_inl] at sourceEdge
      rw [left.edgeAtAtomOnSide_iff]
      refine ⟨source, ?_, ?_, ?_⟩
      · exact (inlAtom left right).injective sourceAtom
      · exact sourceSide
      · exact (inlEdge left right).injective sourceEdge
    · intro source sourceAtom _ _
      rw [disjointUnion_portAtom_inr] at sourceAtom
      exact False.elim
        (inlAtom_ne_inrAtom left right atom (right.portAtom source)
          sourceAtom.symm)
    · exact hAtom
    · exact hSide
    · exact hEdge
  · exact disjointUnion_edgeAtAtomOnSide_inl left right

/-- A right edge is incident to a right atom in the union exactly when the
corresponding source edge is incident to the source atom. -/
@[simp] theorem disjointUnion_edgeAtAtomOnSide_inr_iff
    (left right : RawIncidence) (atom : right.Atom) (side : Side)
    (edge : right.Edge) :
    (disjointUnion left right).EdgeAtAtomOnSide
        (inrAtom left right atom) side (inrEdge left right edge) ↔
      right.EdgeAtAtomOnSide atom side edge := by
  constructor
  · intro h
    rw [(disjointUnion left right).edgeAtAtomOnSide_iff] at h
    rcases h with ⟨port, hAtom, hSide, hEdge⟩
    apply disjointUnion_port_cases left right
      (fun port =>
        (disjointUnion left right).portAtom port = inrAtom left right atom →
        (disjointUnion left right).portSide port = side →
        (disjointUnion left right).portEdge port = inrEdge left right edge →
        right.EdgeAtAtomOnSide atom side edge)
    · intro source sourceAtom _ _
      rw [disjointUnion_portAtom_inl] at sourceAtom
      exact False.elim
        (inlAtom_ne_inrAtom left right (left.portAtom source) atom sourceAtom)
    · intro source sourceAtom sourceSide sourceEdge
      rw [disjointUnion_portAtom_inr] at sourceAtom
      rw [disjointUnion_portSide_inr] at sourceSide
      rw [disjointUnion_portEdge_inr] at sourceEdge
      rw [right.edgeAtAtomOnSide_iff]
      refine ⟨source, ?_, ?_, ?_⟩
      · exact (inrAtom left right).injective sourceAtom
      · exact sourceSide
      · exact (inrEdge left right).injective sourceEdge
    · exact hAtom
    · exact hSide
    · exact hEdge
  · exact disjointUnion_edgeAtAtomOnSide_inr left right

/-- No right edge is incident to a left atom in a disjoint union. -/
theorem not_disjointUnion_edgeAtAtomOnSide_inl_inr
    (left right : RawIncidence) (atom : left.Atom) (side : Side)
    (edge : right.Edge) :
    ¬ (disjointUnion left right).EdgeAtAtomOnSide
      (inlAtom left right atom) side (inrEdge left right edge) := by
  intro h
  rw [(disjointUnion left right).edgeAtAtomOnSide_iff] at h
  rcases h with ⟨port, hAtom, _, hEdge⟩
  apply disjointUnion_port_cases left right
    (fun port =>
      (disjointUnion left right).portAtom port = inlAtom left right atom →
      (disjointUnion left right).portEdge port = inrEdge left right edge →
      False)
  · intro source _ sourceEdge
    rw [disjointUnion_portEdge_inl] at sourceEdge
    exact inlEdge_ne_inrEdge left right (left.portEdge source) edge sourceEdge
  · intro source sourceAtom _
    rw [disjointUnion_portAtom_inr] at sourceAtom
    exact inlAtom_ne_inrAtom left right atom (right.portAtom source)
      sourceAtom.symm
  · exact hAtom
  · exact hEdge

/-- No left edge is incident to a right atom in a disjoint union. -/
theorem not_disjointUnion_edgeAtAtomOnSide_inr_inl
    (left right : RawIncidence) (atom : right.Atom) (side : Side)
    (edge : left.Edge) :
    ¬ (disjointUnion left right).EdgeAtAtomOnSide
      (inrAtom left right atom) side (inlEdge left right edge) := by
  intro h
  rw [(disjointUnion left right).edgeAtAtomOnSide_iff] at h
  rcases h with ⟨port, hAtom, _, hEdge⟩
  apply disjointUnion_port_cases left right
    (fun port =>
      (disjointUnion left right).portAtom port = inrAtom left right atom →
      (disjointUnion left right).portEdge port = inlEdge left right edge →
      False)
  · intro source sourceAtom _
    rw [disjointUnion_portAtom_inl] at sourceAtom
    exact inlAtom_ne_inrAtom left right (left.portAtom source) atom sourceAtom
  · intro source _ sourceEdge
    rw [disjointUnion_portEdge_inr] at sourceEdge
    exact inlEdge_ne_inrEdge left right edge (right.portEdge source)
      sourceEdge.symm
  · exact hAtom
  · exact hEdge

/-! ## Generated adjacency -/

/-- Complete-edge adjacency between injected left edges is exact. -/
@[simp] theorem disjointUnion_moleculeEdgeAdjacent_inl_iff
    (left right : RawIncidence) (first second : left.Edge) :
    (disjointUnion left right).MoleculeEdgeAdjacent
        (inlEdge left right first) (inlEdge left right second) ↔
      left.MoleculeEdgeAdjacent first second := by
  constructor
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    apply disjointUnion_atom_cases left right
      (fun atom =>
        (disjointUnion left right).EdgeAtAtomOnSide atom firstSide
            (inlEdge left right first) →
        (disjointUnion left right).EdgeAtAtomOnSide atom secondSide
            (inlEdge left right second) →
        left.MoleculeEdgeAdjacent first second)
    · intro source sourceFirst sourceSecond
      exact ⟨source, firstSide, secondSide,
        (disjointUnion_edgeAtAtomOnSide_inl_iff left right _ _ _).mp
          sourceFirst,
        (disjointUnion_edgeAtAtomOnSide_inl_iff left right _ _ _).mp
          sourceSecond⟩
    · intro source sourceFirst _
      exact False.elim
        (not_disjointUnion_edgeAtAtomOnSide_inr_inl
          left right source firstSide first sourceFirst)
    · exact hfirst
    · exact hsecond
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    exact ⟨inlAtom left right atom, firstSide, secondSide,
      disjointUnion_edgeAtAtomOnSide_inl left right hfirst,
      disjointUnion_edgeAtAtomOnSide_inl left right hsecond⟩

/-- Complete-edge adjacency between injected right edges is exact. -/
@[simp] theorem disjointUnion_moleculeEdgeAdjacent_inr_iff
    (left right : RawIncidence) (first second : right.Edge) :
    (disjointUnion left right).MoleculeEdgeAdjacent
        (inrEdge left right first) (inrEdge left right second) ↔
      right.MoleculeEdgeAdjacent first second := by
  constructor
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    apply disjointUnion_atom_cases left right
      (fun atom =>
        (disjointUnion left right).EdgeAtAtomOnSide atom firstSide
            (inrEdge left right first) →
        (disjointUnion left right).EdgeAtAtomOnSide atom secondSide
            (inrEdge left right second) →
        right.MoleculeEdgeAdjacent first second)
    · intro source sourceFirst _
      exact False.elim
        (not_disjointUnion_edgeAtAtomOnSide_inl_inr
          left right source firstSide first sourceFirst)
    · intro source sourceFirst sourceSecond
      exact ⟨source, firstSide, secondSide,
        (disjointUnion_edgeAtAtomOnSide_inr_iff left right _ _ _).mp
          sourceFirst,
        (disjointUnion_edgeAtAtomOnSide_inr_iff left right _ _ _).mp
          sourceSecond⟩
    · exact hfirst
    · exact hsecond
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    exact ⟨inrAtom left right atom, firstSide, secondSide,
      disjointUnion_edgeAtAtomOnSide_inr left right hfirst,
      disjointUnion_edgeAtAtomOnSide_inr left right hsecond⟩

/-- A complete-edge adjacency step cannot cross from the left summand to the
right summand. -/
theorem not_disjointUnion_moleculeEdgeAdjacent_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ (disjointUnion left right).MoleculeEdgeAdjacent
      (inlEdge left right first) (inrEdge left right second) := by
  rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
  apply disjointUnion_atom_cases left right
    (fun atom =>
      (disjointUnion left right).EdgeAtAtomOnSide atom firstSide
          (inlEdge left right first) →
      (disjointUnion left right).EdgeAtAtomOnSide atom secondSide
          (inrEdge left right second) →
      False)
  · intro source _ sourceSecond
    exact not_disjointUnion_edgeAtAtomOnSide_inl_inr
      left right source secondSide second sourceSecond
  · intro source sourceFirst _
    exact not_disjointUnion_edgeAtAtomOnSide_inr_inl
      left right source firstSide first sourceFirst
  · exact hfirst
  · exact hsecond

/-! ## Complete connectivity -/

/-- Connectivity transported back to the unique source summands.  Mixed
source summands are deliberately assigned `False`. -/
def DisjointUnionSourceSameMoleculeComponent (left right : RawIncidence)
    (first second : (disjointUnion left right).Edge) : Prop :=
  match (disjointUnionEdgeEquiv left right).symm first,
      (disjointUnionEdgeEquiv left right).symm second with
  | .inl sourceFirst, .inl sourceSecond =>
      left.SameMoleculeComponent sourceFirst sourceSecond
  | .inr sourceFirst, .inr sourceSecond =>
      right.SameMoleculeComponent sourceFirst sourceSecond
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False

@[simp] theorem disjointUnionSourceSameMoleculeComponent_inl_inl
    (left right : RawIncidence) (first second : left.Edge) :
    DisjointUnionSourceSameMoleculeComponent left right
        (inlEdge left right first) (inlEdge left right second) ↔
      left.SameMoleculeComponent first second := by
  simp [DisjointUnionSourceSameMoleculeComponent, inlEdge]

@[simp] theorem disjointUnionSourceSameMoleculeComponent_inr_inr
    (left right : RawIncidence) (first second : right.Edge) :
    DisjointUnionSourceSameMoleculeComponent left right
        (inrEdge left right first) (inrEdge left right second) ↔
      right.SameMoleculeComponent first second := by
  simp [DisjointUnionSourceSameMoleculeComponent, inrEdge]

@[simp] theorem not_disjointUnionSourceSameMoleculeComponent_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ DisjointUnionSourceSameMoleculeComponent left right
      (inlEdge left right first) (inrEdge left right second) := by
  simp [DisjointUnionSourceSameMoleculeComponent, inlEdge, inrEdge]

@[simp] theorem not_disjointUnionSourceSameMoleculeComponent_inr_inl
    (left right : RawIncidence) (first : right.Edge) (second : left.Edge) :
    ¬ DisjointUnionSourceSameMoleculeComponent left right
      (inrEdge left right first) (inlEdge left right second) := by
  simp [DisjointUnionSourceSameMoleculeComponent, inlEdge, inrEdge]

/-- Source-side connectivity is reflexive. -/
theorem disjointUnionSourceSameMoleculeComponent_refl
    (left right : RawIncidence)
    (edge : (disjointUnion left right).Edge) :
    DisjointUnionSourceSameMoleculeComponent left right edge edge := by
  apply disjointUnion_edge_cases left right
    (fun edge => DisjointUnionSourceSameMoleculeComponent left right edge edge)
  · intro source
    exact (disjointUnionSourceSameMoleculeComponent_inl_inl
      left right source source).mpr (Relation.EqvGen.refl _)
  · intro source
    exact (disjointUnionSourceSameMoleculeComponent_inr_inr
      left right source source).mpr (Relation.EqvGen.refl _)

/-- Source-side connectivity is symmetric. -/
theorem DisjointUnionSourceSameMoleculeComponent.symm
    {left right : RawIncidence}
    {first second : (disjointUnion left right).Edge}
    (hsame : DisjointUnionSourceSameMoleculeComponent
      left right first second) :
    DisjointUnionSourceSameMoleculeComponent left right second first := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      DisjointUnionSourceSameMoleculeComponent left right first second →
        DisjointUnionSourceSameMoleculeComponent left right second first)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameMoleculeComponent left right
            (inlEdge left right sourceFirst) second →
          DisjointUnionSourceSameMoleculeComponent left right second
            (inlEdge left right sourceFirst))
    · intro sourceSecond h
      exact (disjointUnionSourceSameMoleculeComponent_inl_inl
        left right sourceSecond sourceFirst).mpr
          (Relation.EqvGen.symm _ _
            ((disjointUnionSourceSameMoleculeComponent_inl_inl
              left right sourceFirst sourceSecond).mp h))
    · intro _ h
      exact False.elim
        ((not_disjointUnionSourceSameMoleculeComponent_inl_inr
          left right sourceFirst _ h))
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameMoleculeComponent left right
            (inrEdge left right sourceFirst) second →
          DisjointUnionSourceSameMoleculeComponent left right second
            (inrEdge left right sourceFirst))
    · intro _ h
      exact False.elim
        ((not_disjointUnionSourceSameMoleculeComponent_inr_inl
          left right sourceFirst _ h))
    · intro sourceSecond h
      exact (disjointUnionSourceSameMoleculeComponent_inr_inr
        left right sourceSecond sourceFirst).mpr
          (Relation.EqvGen.symm _ _
            ((disjointUnionSourceSameMoleculeComponent_inr_inr
              left right sourceFirst sourceSecond).mp h))
  · exact hsame

/-- Source-side connectivity is transitive. -/
theorem DisjointUnionSourceSameMoleculeComponent.trans
    {left right : RawIncidence}
    {first second third : (disjointUnion left right).Edge}
    (hfirst : DisjointUnionSourceSameMoleculeComponent
      left right first second)
    (hsecond : DisjointUnionSourceSameMoleculeComponent
      left right second third) :
    DisjointUnionSourceSameMoleculeComponent left right first third := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      DisjointUnionSourceSameMoleculeComponent left right first second →
      DisjointUnionSourceSameMoleculeComponent left right second third →
        DisjointUnionSourceSameMoleculeComponent left right first third)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameMoleculeComponent left right
            (inlEdge left right sourceFirst) second →
        DisjointUnionSourceSameMoleculeComponent left right second third →
          DisjointUnionSourceSameMoleculeComponent left right
            (inlEdge left right sourceFirst) third)
    · intro sourceSecond hleft
      apply disjointUnion_edge_cases left right
        (fun third =>
          DisjointUnionSourceSameMoleculeComponent left right
              (inlEdge left right sourceSecond) third →
            DisjointUnionSourceSameMoleculeComponent left right
              (inlEdge left right sourceFirst) third)
      · intro sourceThird hright
        exact (disjointUnionSourceSameMoleculeComponent_inl_inl
          left right sourceFirst sourceThird).mpr
            (Relation.EqvGen.trans _ _ _
              ((disjointUnionSourceSameMoleculeComponent_inl_inl
                left right sourceFirst sourceSecond).mp hleft)
              ((disjointUnionSourceSameMoleculeComponent_inl_inl
                left right sourceSecond sourceThird).mp hright))
      · intro _ hright
        exact False.elim
          (not_disjointUnionSourceSameMoleculeComponent_inl_inr
            left right sourceSecond _ hright)
    · intro _ hleft _
      exact False.elim
        (not_disjointUnionSourceSameMoleculeComponent_inl_inr
          left right sourceFirst _ hleft)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        DisjointUnionSourceSameMoleculeComponent left right
            (inrEdge left right sourceFirst) second →
        DisjointUnionSourceSameMoleculeComponent left right second third →
          DisjointUnionSourceSameMoleculeComponent left right
            (inrEdge left right sourceFirst) third)
    · intro _ hleft _
      exact False.elim
        (not_disjointUnionSourceSameMoleculeComponent_inr_inl
          left right sourceFirst _ hleft)
    · intro sourceSecond hleft
      apply disjointUnion_edge_cases left right
        (fun third =>
          DisjointUnionSourceSameMoleculeComponent left right
              (inrEdge left right sourceSecond) third →
            DisjointUnionSourceSameMoleculeComponent left right
              (inrEdge left right sourceFirst) third)
      · intro _ hright
        exact False.elim
          (not_disjointUnionSourceSameMoleculeComponent_inr_inl
            left right sourceSecond _ hright)
      · intro sourceThird hright
        exact (disjointUnionSourceSameMoleculeComponent_inr_inr
          left right sourceFirst sourceThird).mpr
            (Relation.EqvGen.trans _ _ _
              ((disjointUnionSourceSameMoleculeComponent_inr_inr
                left right sourceFirst sourceSecond).mp hleft)
              ((disjointUnionSourceSameMoleculeComponent_inr_inr
                left right sourceSecond sourceThird).mp hright))
  · exact hfirst
  · exact hsecond

/-- Every union adjacency step transports to connectivity inside one source
summand. -/
theorem disjointUnionSourceSameMoleculeComponent_of_adjacent
    (left right : RawIncidence)
    {first second : (disjointUnion left right).Edge}
    (hadjacent : (disjointUnion left right).MoleculeEdgeAdjacent
      first second) :
    DisjointUnionSourceSameMoleculeComponent left right first second := by
  apply disjointUnion_edge_cases left right
    (fun first =>
      (disjointUnion left right).MoleculeEdgeAdjacent first second →
        DisjointUnionSourceSameMoleculeComponent left right first second)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        (disjointUnion left right).MoleculeEdgeAdjacent
            (inlEdge left right sourceFirst) second →
          DisjointUnionSourceSameMoleculeComponent left right
            (inlEdge left right sourceFirst) second)
    · intro sourceSecond h
      exact (disjointUnionSourceSameMoleculeComponent_inl_inl
        left right sourceFirst sourceSecond).mpr
          (Relation.EqvGen.rel _ _
            ((disjointUnion_moleculeEdgeAdjacent_inl_iff
              left right sourceFirst sourceSecond).mp h))
    · intro sourceSecond h
      exact False.elim
        (not_disjointUnion_moleculeEdgeAdjacent_inl_inr
          left right sourceFirst sourceSecond h)
  · intro sourceFirst
    apply disjointUnion_edge_cases left right
      (fun second =>
        (disjointUnion left right).MoleculeEdgeAdjacent
            (inrEdge left right sourceFirst) second →
          DisjointUnionSourceSameMoleculeComponent left right
            (inrEdge left right sourceFirst) second)
    · intro sourceSecond h
      exact False.elim
        (not_disjointUnion_moleculeEdgeAdjacent_inl_inr
          left right sourceSecond sourceFirst
          ((disjointUnion left right).moleculeEdgeAdjacent_symm h))
    · intro sourceSecond h
      exact (disjointUnionSourceSameMoleculeComponent_inr_inr
        left right sourceFirst sourceSecond).mpr
          (Relation.EqvGen.rel _ _
            ((disjointUnion_moleculeEdgeAdjacent_inr_iff
              left right sourceFirst sourceSecond).mp h))
  · exact hadjacent

/-- A complete connectivity path in the union never leaves its source
summand. -/
theorem disjointUnionSourceSameMoleculeComponent_of_same
    (left right : RawIncidence)
    {first second : (disjointUnion left right).Edge}
    (hsame : (disjointUnion left right).SameMoleculeComponent first second) :
    DisjointUnionSourceSameMoleculeComponent left right first second := by
  induction hsame with
  | rel first second hadjacent =>
      exact disjointUnionSourceSameMoleculeComponent_of_adjacent
        left right hadjacent
  | refl edge =>
      exact disjointUnionSourceSameMoleculeComponent_refl left right edge
  | symm first second _ ih =>
      exact ih.symm
  | trans first second third _ _ ihFirst ihSecond =>
      exact ihFirst.trans ihSecond

/-- Left complete connectivity is preserved by the coproduct injection. -/
theorem sameMoleculeComponent_disjointUnion_inl
    (left right : RawIncidence) {first second : left.Edge}
    (hsame : left.SameMoleculeComponent first second) :
    (disjointUnion left right).SameMoleculeComponent
      (inlEdge left right first) (inlEdge left right second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((disjointUnion_moleculeEdgeAdjacent_inl_iff
          left right first second).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Right complete connectivity is preserved by the coproduct injection. -/
theorem sameMoleculeComponent_disjointUnion_inr
    (left right : RawIncidence) {first second : right.Edge}
    (hsame : right.SameMoleculeComponent first second) :
    (disjointUnion left right).SameMoleculeComponent
      (inrEdge left right first) (inrEdge left right second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((disjointUnion_moleculeEdgeAdjacent_inr_iff
          left right first second).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Complete connectivity between left edges is preserved and reflected. -/
@[simp] theorem disjointUnion_sameMoleculeComponent_inl_iff
    (left right : RawIncidence) (first second : left.Edge) :
    (disjointUnion left right).SameMoleculeComponent
        (inlEdge left right first) (inlEdge left right second) ↔
      left.SameMoleculeComponent first second := by
  constructor
  · intro h
    exact (disjointUnionSourceSameMoleculeComponent_inl_inl
      left right first second).mp
        (disjointUnionSourceSameMoleculeComponent_of_same left right h)
  · exact sameMoleculeComponent_disjointUnion_inl left right

/-- Complete connectivity between right edges is preserved and reflected. -/
@[simp] theorem disjointUnion_sameMoleculeComponent_inr_iff
    (left right : RawIncidence) (first second : right.Edge) :
    (disjointUnion left right).SameMoleculeComponent
        (inrEdge left right first) (inrEdge left right second) ↔
      right.SameMoleculeComponent first second := by
  constructor
  · intro h
    exact (disjointUnionSourceSameMoleculeComponent_inr_inr
      left right first second).mp
        (disjointUnionSourceSameMoleculeComponent_of_same left right h)
  · exact sameMoleculeComponent_disjointUnion_inr left right

/-- No complete connectivity path crosses from a left edge to a right edge. -/
theorem not_disjointUnion_sameMoleculeComponent_inl_inr
    (left right : RawIncidence) (first : left.Edge) (second : right.Edge) :
    ¬ (disjointUnion left right).SameMoleculeComponent
      (inlEdge left right first) (inrEdge left right second) := by
  intro hsame
  exact not_disjointUnionSourceSameMoleculeComponent_inl_inr
    left right first second
      (disjointUnionSourceSameMoleculeComponent_of_same left right hsame)

/-! ## The exact component equivalence -/

/-- Injection of a left complete component into the complete components of
the disjoint union. -/
def disjointUnionComponentInl (left right : RawIncidence) :
    left.MoleculeComponent → (disjointUnion left right).MoleculeComponent :=
  Quotient.map (inlEdge left right) fun _ _ hsame =>
    sameMoleculeComponent_disjointUnion_inl left right hsame

/-- Injection of a right complete component into the complete components of
the disjoint union. -/
def disjointUnionComponentInr (left right : RawIncidence) :
    right.MoleculeComponent → (disjointUnion left right).MoleculeComponent :=
  Quotient.map (inrEdge left right) fun _ _ hsame =>
    sameMoleculeComponent_disjointUnion_inr left right hsame

@[simp] theorem disjointUnionComponentInl_componentOfEdge
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionComponentInl left right (left.moleculeComponentOfEdge edge) =
      (disjointUnion left right).moleculeComponentOfEdge
        (inlEdge left right edge) :=
  rfl

@[simp] theorem disjointUnionComponentInr_componentOfEdge
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionComponentInr left right (right.moleculeComponentOfEdge edge) =
      (disjointUnion left right).moleculeComponentOfEdge
        (inrEdge left right edge) :=
  rfl

/-- The left component injection is injective. -/
theorem disjointUnionComponentInl_injective (left right : RawIncidence) :
    Function.Injective (disjointUnionComponentInl left right) := by
  intro first second h
  refine Quotient.inductionOn first ?_ h
  intro firstEdge
  refine Quotient.inductionOn second ?_
  intro secondEdge hcomponents
  apply Quotient.sound
  change (disjointUnion left right).moleculeComponentOfEdge
      (inlEdge left right firstEdge) =
    (disjointUnion left right).moleculeComponentOfEdge
      (inlEdge left right secondEdge) at hcomponents
  exact (disjointUnion_sameMoleculeComponent_inl_iff
    left right firstEdge secondEdge).mp
      ((disjointUnion left right).moleculeComponentOfEdge_eq_iff
        (inlEdge left right firstEdge)
        (inlEdge left right secondEdge) |>.mp hcomponents)

/-- The right component injection is injective. -/
theorem disjointUnionComponentInr_injective (left right : RawIncidence) :
    Function.Injective (disjointUnionComponentInr left right) := by
  intro first second h
  refine Quotient.inductionOn first ?_ h
  intro firstEdge
  refine Quotient.inductionOn second ?_
  intro secondEdge hcomponents
  apply Quotient.sound
  change (disjointUnion left right).moleculeComponentOfEdge
      (inrEdge left right firstEdge) =
    (disjointUnion left right).moleculeComponentOfEdge
      (inrEdge left right secondEdge) at hcomponents
  exact (disjointUnion_sameMoleculeComponent_inr_iff
    left right firstEdge secondEdge).mp
      ((disjointUnion left right).moleculeComponentOfEdge_eq_iff
        (inrEdge left right firstEdge)
        (inrEdge left right secondEdge) |>.mp hcomponents)

/-- Images of left and right complete components are disjoint. -/
theorem disjointUnionComponentInl_ne_componentInr
    (left right : RawIncidence) (leftComponent : left.MoleculeComponent)
    (rightComponent : right.MoleculeComponent) :
    disjointUnionComponentInl left right leftComponent ≠
      disjointUnionComponentInr left right rightComponent := by
  refine Quotient.inductionOn leftComponent ?_
  intro leftEdge
  refine Quotient.inductionOn rightComponent ?_
  intro rightEdge h
  change (disjointUnion left right).moleculeComponentOfEdge
      (inlEdge left right leftEdge) =
    (disjointUnion left right).moleculeComponentOfEdge
      (inrEdge left right rightEdge) at h
  exact not_disjointUnion_sameMoleculeComponent_inl_inr
    left right leftEdge rightEdge
      ((disjointUnion left right).moleculeComponentOfEdge_eq_iff
        (inlEdge left right leftEdge)
        (inrEdge left right rightEdge) |>.mp h)

/-- Recover the unique source summand and source complete component of one
union component. -/
def disjointUnionComponentSource (left right : RawIncidence) :
    (disjointUnion left right).MoleculeComponent →
      left.MoleculeComponent ⊕ right.MoleculeComponent :=
  Quotient.lift
    (fun edge =>
      match (disjointUnionEdgeEquiv left right).symm edge with
      | .inl source => .inl (left.moleculeComponentOfEdge source)
      | .inr source => .inr (right.moleculeComponentOfEdge source))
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
              exact (disjointUnion_sameMoleculeComponent_inl_iff
                left right firstEdge secondEdge).mp hsame
          | inr secondEdge =>
              simp only [Equiv.symm_apply_apply]
              exact False.elim
                (not_disjointUnion_sameMoleculeComponent_inl_inr
                  left right firstEdge secondEdge hsame)
      | inr firstEdge =>
          cases secondSource with
          | inl secondEdge =>
              simp only [Equiv.symm_apply_apply]
              exact False.elim
                (not_disjointUnion_sameMoleculeComponent_inl_inr
                  left right secondEdge firstEdge
                  (Relation.EqvGen.symm _ _ hsame))
          | inr secondEdge =>
              simp only [Equiv.symm_apply_apply]
              apply congrArg Sum.inr
              apply Quotient.sound
              exact (disjointUnion_sameMoleculeComponent_inr_iff
                left right firstEdge secondEdge).mp hsame)

@[simp] theorem disjointUnionComponentSource_componentOfEdge_inl
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionComponentSource left right
        ((disjointUnion left right).moleculeComponentOfEdge
          (inlEdge left right edge)) =
      Sum.inl (left.moleculeComponentOfEdge edge) := by
  change (match (disjointUnionEdgeEquiv left right).symm
      (disjointUnionEdgeEquiv left right (Sum.inl edge)) with
    | Sum.inl source => Sum.inl (left.moleculeComponentOfEdge source)
    | Sum.inr source => Sum.inr (right.moleculeComponentOfEdge source)) =
      Sum.inl (left.moleculeComponentOfEdge edge)
  simp

@[simp] theorem disjointUnionComponentSource_componentOfEdge_inr
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionComponentSource left right
        ((disjointUnion left right).moleculeComponentOfEdge
          (inrEdge left right edge)) =
      Sum.inr (right.moleculeComponentOfEdge edge) := by
  change (match (disjointUnionEdgeEquiv left right).symm
      (disjointUnionEdgeEquiv left right (Sum.inr edge)) with
    | Sum.inl source => Sum.inl (left.moleculeComponentOfEdge source)
    | Sum.inr source => Sum.inr (right.moleculeComponentOfEdge source)) =
      Sum.inr (right.moleculeComponentOfEdge edge)
  simp

/-- Complete components of a disjoint union are exactly the sum of the two
source complete-component carriers. -/
def disjointUnionComponentEquiv (left right : RawIncidence) :
    left.MoleculeComponent ⊕ right.MoleculeComponent ≃
      (disjointUnion left right).MoleculeComponent where
  toFun
    | .inl component => disjointUnionComponentInl left right component
    | .inr component => disjointUnionComponentInr left right component
  invFun := disjointUnionComponentSource left right
  left_inv component := by
    cases component with
    | inl component =>
        refine Quotient.inductionOn component ?_
        intro edge
        change disjointUnionComponentSource left right
            (disjointUnionComponentInl left right
              (left.moleculeComponentOfEdge edge)) =
          Sum.inl (left.moleculeComponentOfEdge edge)
        rw [disjointUnionComponentInl_componentOfEdge,
          disjointUnionComponentSource_componentOfEdge_inl]
    | inr component =>
        refine Quotient.inductionOn component ?_
        intro edge
        change disjointUnionComponentSource left right
            (disjointUnionComponentInr left right
              (right.moleculeComponentOfEdge edge)) =
          Sum.inr (right.moleculeComponentOfEdge edge)
        rw [disjointUnionComponentInr_componentOfEdge,
          disjointUnionComponentSource_componentOfEdge_inr]
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    apply disjointUnion_edge_cases left right
      (fun edge =>
        (match disjointUnionComponentSource left right
            ((disjointUnion left right).moleculeComponentOfEdge edge) with
          | .inl component => disjointUnionComponentInl left right component
          | .inr component => disjointUnionComponentInr left right component) =
        (disjointUnion left right).moleculeComponentOfEdge edge)
    · intro source
      simp
    · intro source
      simp

@[simp] theorem disjointUnionComponentEquiv_inl
    (left right : RawIncidence) (component : left.MoleculeComponent) :
    disjointUnionComponentEquiv left right (.inl component) =
      disjointUnionComponentInl left right component :=
  rfl

@[simp] theorem disjointUnionComponentEquiv_inr
    (left right : RawIncidence) (component : right.MoleculeComponent) :
    disjointUnionComponentEquiv left right (.inr component) =
      disjointUnionComponentInr left right component :=
  rfl

@[simp] theorem disjointUnionComponentEquiv_componentOfEdge_inl
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionComponentEquiv left right
        (.inl (left.moleculeComponentOfEdge edge)) =
      (disjointUnion left right).moleculeComponentOfEdge
        (inlEdge left right edge) :=
  rfl

@[simp] theorem disjointUnionComponentEquiv_componentOfEdge_inr
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionComponentEquiv left right
        (.inr (right.moleculeComponentOfEdge edge)) =
      (disjointUnion left right).moleculeComponentOfEdge
        (inrEdge left right edge) :=
  rfl

/-! ## Components owned by atoms and lines -/

/-- The complete component canonically owned by an atom, selected through
the first of its two bottom ports.  The next theorem shows that the result
does not depend on this presentation when compared with any incident edge. -/
def moleculeComponentOfAtom (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    M.MoleculeComponent :=
  M.moleculeComponentOfEdge
    (M.portEdge (M.bottomPortPair hbottom atom).first)

/-- Every edge incident to an atom has the atom's canonical complete
component owner. -/
theorem moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    (M : RawIncidence) (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (side : Side) (edge : M.Edge)
    (hincidence : M.EdgeAtAtomOnSide atom side edge) :
    M.moleculeComponentOfEdge edge =
      M.moleculeComponentOfAtom hbottom atom := by
  rw [moleculeComponentOfAtom, M.moleculeComponentOfEdge_eq_iff]
  exact Relation.EqvGen.rel _ _
    ⟨atom, side, .bottom, hincidence,
      edgeAtAtomOnBottom_portEdge
        (M.bottomPortPair hbottom atom).first_mem⟩

/-- Atom ownership is computed exactly on the left summand. -/
@[simp] theorem disjointUnionComponentEquiv_componentOfAtom_inl
    (left right : RawIncidence)
    (hleft : left.AtomsHaveTwoBottomPorts)
    (hright : right.AtomsHaveTwoBottomPorts) (atom : left.Atom) :
    disjointUnionComponentEquiv left right
        (.inl (left.moleculeComponentOfAtom hleft atom)) =
      (disjointUnion left right).moleculeComponentOfAtom
        (disjointUnion_atomsHaveTwoBottomPorts left right hleft hright)
        (inlAtom left right atom) := by
  rw [moleculeComponentOfAtom,
    disjointUnionComponentEquiv_componentOfEdge_inl]
  exact (disjointUnion left right)
    |>.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      (disjointUnion_atomsHaveTwoBottomPorts left right hleft hright)
      (inlAtom left right atom) .bottom
      (inlEdge left right
        (left.portEdge (left.bottomPortPair hleft atom).first))
      (disjointUnion_edgeAtAtomOnSide_inl left right
        (edgeAtAtomOnBottom_portEdge
          (left.bottomPortPair hleft atom).first_mem))

/-- Atom ownership is computed exactly on the right summand. -/
@[simp] theorem disjointUnionComponentEquiv_componentOfAtom_inr
    (left right : RawIncidence)
    (hleft : left.AtomsHaveTwoBottomPorts)
    (hright : right.AtomsHaveTwoBottomPorts) (atom : right.Atom) :
    disjointUnionComponentEquiv left right
        (.inr (right.moleculeComponentOfAtom hright atom)) =
      (disjointUnion left right).moleculeComponentOfAtom
        (disjointUnion_atomsHaveTwoBottomPorts left right hleft hright)
        (inrAtom left right atom) := by
  rw [moleculeComponentOfAtom,
    disjointUnionComponentEquiv_componentOfEdge_inr]
  exact (disjointUnion left right)
    |>.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      (disjointUnion_atomsHaveTwoBottomPorts left right hleft hright)
      (inrAtom left right atom) .bottom
      (inrEdge left right
        (right.portEdge (right.bottomPortPair hright atom).first))
      (disjointUnion_edgeAtAtomOnSide_inr left right
        (edgeAtAtomOnBottom_portEdge
          (right.bottomPortPair hright atom).first_mem))

/-- Particle-line ownership is computed exactly on the left summand. -/
@[simp] theorem disjointUnionComponentEquiv_componentOfLine_inl
    (left right : RawIncidence) (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) (line : left.Line) :
    disjointUnionComponentEquiv left right
        (.inl (left.moleculeComponentOfLine hleft line)) =
      (disjointUnion left right).moleculeComponentOfLine
        (disjointUnionLineEndWellFormed left right hleft hright)
        (inlLine left right line) := by
  unfold moleculeComponentOfLine
  rw [disjointUnionComponentEquiv_componentOfEdge_inl,
    disjointUnion_bottomEndOf_inl left right hleft hright]
  rfl

/-- Particle-line ownership is computed exactly on the right summand. -/
@[simp] theorem disjointUnionComponentEquiv_componentOfLine_inr
    (left right : RawIncidence) (hleft : left.LineEndWellFormed)
    (hright : right.LineEndWellFormed) (line : right.Line) :
    disjointUnionComponentEquiv left right
        (.inr (right.moleculeComponentOfLine hright line)) =
      (disjointUnion left right).moleculeComponentOfLine
        (disjointUnionLineEndWellFormed left right hleft hright)
        (inrLine left right line) := by
  unfold moleculeComponentOfLine
  rw [disjointUnionComponentEquiv_componentOfEdge_inr,
    disjointUnion_bottomEndOf_inr left right hleft hright]
  rfl

/-! ## Finite component classification -/

/-- The finite set of all complete components, obtained as the image of the
finite edge carrier. -/
def moleculeComponentFinset (M : RawIncidence) :
    Finset M.MoleculeComponent := by
  classical
  exact M.edgeFinset.image M.moleculeComponentOfEdge

@[simp] theorem mem_moleculeComponentFinset (M : RawIncidence)
    (component : M.MoleculeComponent) :
    component ∈ M.moleculeComponentFinset := by
  classical
  refine Quotient.inductionOn component ?_
  intro edge
  exact Finset.mem_image.mpr ⟨edge, by simp, rfl⟩

/-- The injective map of left components into union components. -/
def disjointUnionComponentInlEmbedding (left right : RawIncidence) :
    left.MoleculeComponent ↪ (disjointUnion left right).MoleculeComponent :=
  ⟨disjointUnionComponentInl left right,
    disjointUnionComponentInl_injective left right⟩

/-- The injective map of right components into union components. -/
def disjointUnionComponentInrEmbedding (left right : RawIncidence) :
    right.MoleculeComponent ↪ (disjointUnion left right).MoleculeComponent :=
  ⟨disjointUnionComponentInr left right,
    disjointUnionComponentInr_injective left right⟩

/-- All union components originating in the left summand. -/
def disjointUnionLeftComponents (left right : RawIncidence) :
    Finset (disjointUnion left right).MoleculeComponent := by
  classical
  exact left.moleculeComponentFinset.map
    (disjointUnionComponentInlEmbedding left right)

/-- All union components originating in the right summand. -/
def disjointUnionRightComponents (left right : RawIncidence) :
    Finset (disjointUnion left right).MoleculeComponent := by
  classical
  exact right.moleculeComponentFinset.map
    (disjointUnionComponentInrEmbedding left right)

@[simp] theorem disjointUnionComponentInl_mem_leftComponents
    (left right : RawIncidence) (component : left.MoleculeComponent) :
    disjointUnionComponentInl left right component ∈
      disjointUnionLeftComponents left right := by
  classical
  rw [disjointUnionLeftComponents]
  exact Finset.mem_map.mpr ⟨component, by simp, rfl⟩

@[simp] theorem disjointUnionComponentInr_mem_rightComponents
    (left right : RawIncidence) (component : right.MoleculeComponent) :
    disjointUnionComponentInr left right component ∈
      disjointUnionRightComponents left right := by
  classical
  rw [disjointUnionRightComponents]
  exact Finset.mem_map.mpr ⟨component, by simp, rfl⟩

@[simp] theorem disjointUnionComponentInr_not_mem_leftComponents
    (left right : RawIncidence) (component : right.MoleculeComponent) :
    disjointUnionComponentInr left right component ∉
      disjointUnionLeftComponents left right := by
  classical
  intro h
  rw [disjointUnionLeftComponents] at h
  obtain ⟨leftComponent, _, heq⟩ := Finset.mem_map.mp h
  exact disjointUnionComponentInl_ne_componentInr
    left right leftComponent component heq

@[simp] theorem disjointUnionComponentInl_not_mem_rightComponents
    (left right : RawIncidence) (component : left.MoleculeComponent) :
    disjointUnionComponentInl left right component ∉
      disjointUnionRightComponents left right := by
  classical
  intro h
  rw [disjointUnionRightComponents] at h
  obtain ⟨rightComponent, _, heq⟩ := Finset.mem_map.mp h
  exact disjointUnionComponentInl_ne_componentInr
    left right component rightComponent heq.symm

/-- The two finite component images are disjoint. -/
theorem disjointUnion_leftComponents_disjoint_rightComponents
    (left right : RawIncidence) :
    Disjoint (disjointUnionLeftComponents left right)
      (disjointUnionRightComponents left right) := by
  classical
  rw [Finset.disjoint_left]
  intro component hleft hright
  rw [disjointUnionLeftComponents] at hleft
  obtain ⟨leftComponent, _, rfl⟩ := Finset.mem_map.mp hleft
  exact disjointUnionComponentInl_not_mem_rightComponents
    left right leftComponent hright

/-- Every union component belongs to one of the two source images.  Together
with `disjointUnion_leftComponents_disjoint_rightComponents`, this is the
exact finite partition statement. -/
theorem disjointUnion_component_mem_left_or_right
    (left right : RawIncidence)
    (component : (disjointUnion left right).MoleculeComponent) :
    component ∈ disjointUnionLeftComponents left right ∨
      component ∈ disjointUnionRightComponents left right := by
  generalize hsource :
    (disjointUnionComponentEquiv left right).symm component = source
  cases source with
  | inl source =>
      have hcomponent : disjointUnionComponentEquiv left right
          (Sum.inl source) = component := by
        rw [← hsource]
        exact (disjointUnionComponentEquiv left right).apply_symm_apply component
      left
      rw [← hcomponent, disjointUnionComponentEquiv_inl]
      exact disjointUnionComponentInl_mem_leftComponents left right source
  | inr source =>
      have hcomponent : disjointUnionComponentEquiv left right
          (Sum.inr source) = component := by
        rw [← hsource]
        exact (disjointUnionComponentEquiv left right).apply_symm_apply component
      right
      rw [← hcomponent, disjointUnionComponentEquiv_inr]
      exact disjointUnionComponentInr_mem_rightComponents left right source

/-- Exact membership classification for the left component image. -/
theorem mem_disjointUnionLeftComponents_iff
    (left right : RawIncidence)
    (component : (disjointUnion left right).MoleculeComponent) :
    component ∈ disjointUnionLeftComponents left right ↔
      ∃ source : left.MoleculeComponent,
        component = disjointUnionComponentInl left right source := by
  classical
  constructor
  · intro h
    rw [disjointUnionLeftComponents] at h
    obtain ⟨source, _, heq⟩ := Finset.mem_map.mp h
    exact ⟨source, heq.symm⟩
  · rintro ⟨source, rfl⟩
    simp

/-- Exact membership classification for the right component image. -/
theorem mem_disjointUnionRightComponents_iff
    (left right : RawIncidence)
    (component : (disjointUnion left right).MoleculeComponent) :
    component ∈ disjointUnionRightComponents left right ↔
      ∃ source : right.MoleculeComponent,
        component = disjointUnionComponentInr left right source := by
  classical
  constructor
  · intro h
    rw [disjointUnionRightComponents] at h
    obtain ⟨source, _, heq⟩ := Finset.mem_map.mp h
    exact ⟨source, heq.symm⟩
  · rintro ⟨source, rfl⟩
    simp

end

end RawIncidence

namespace MoleculeData

noncomputable section

/-- The complete components of a data-level disjoint union which originate
in its left input. -/
abbrev disjointUnionDataLeftComponents (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    Finset (disjointUnionData left right bounds_eq).incidence.MoleculeComponent :=
  RawIncidence.disjointUnionLeftComponents left.incidence right.incidence

/-- The complete components of a data-level disjoint union which originate
in its right input. -/
abbrev disjointUnionDataRightComponents (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    Finset (disjointUnionData left right bounds_eq).incidence.MoleculeComponent :=
  RawIncidence.disjointUnionRightComponents left.incidence right.incidence

@[simp] theorem edgeInDisjointUnionLeftComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (edge : left.incidence.Edge) :
    (disjointUnionData left right bounds_eq).EdgeInMoleculeComponents
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inlEdge left.incidence right.incidence edge) := by
  unfold EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        (RawIncidence.inlEdge left.incidence right.incidence edge) ∈
    RawIncidence.disjointUnionLeftComponents
      left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentInl_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInl_mem_leftComponents
    left.incidence right.incidence (left.incidence.moleculeComponentOfEdge edge)

@[simp] theorem not_edgeInDisjointUnionLeftComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (edge : right.incidence.Edge) :
    ¬ (disjointUnionData left right bounds_eq).EdgeInMoleculeComponents
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inrEdge left.incidence right.incidence edge) := by
  unfold EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        (RawIncidence.inrEdge left.incidence right.incidence edge) ∉
    RawIncidence.disjointUnionLeftComponents
      left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentInr_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInr_not_mem_leftComponents
    left.incidence right.incidence (right.incidence.moleculeComponentOfEdge edge)

@[simp] theorem edgeInDisjointUnionRightComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (edge : right.incidence.Edge) :
    (disjointUnionData left right bounds_eq).EdgeInMoleculeComponents
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inrEdge left.incidence right.incidence edge) := by
  unfold EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        (RawIncidence.inrEdge left.incidence right.incidence edge) ∈
    RawIncidence.disjointUnionRightComponents
      left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentInr_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInr_mem_rightComponents
    left.incidence right.incidence (right.incidence.moleculeComponentOfEdge edge)

@[simp] theorem not_edgeInDisjointUnionRightComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (edge : left.incidence.Edge) :
    ¬ (disjointUnionData left right bounds_eq).EdgeInMoleculeComponents
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inlEdge left.incidence right.incidence edge) := by
  unfold EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        (RawIncidence.inlEdge left.incidence right.incidence edge) ∉
    RawIncidence.disjointUnionRightComponents
      left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentInl_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInl_not_mem_rightComponents
    left.incidence right.incidence (left.incidence.moleculeComponentOfEdge edge)

@[simp] theorem portInDisjointUnionLeftComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : left.incidence.Port) :
    (disjointUnionData left right bounds_eq).PortInMoleculeComponents
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inlPort left.incidence right.incidence port) := by
  unfold PortInMoleculeComponents EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        ((RawIncidence.disjointUnion left.incidence right.incidence).portEdge
          (RawIncidence.inlPort left.incidence right.incidence port)) ∈
    RawIncidence.disjointUnionLeftComponents left.incidence right.incidence
  rw [RawIncidence.disjointUnion_portEdge_inl,
    ← RawIncidence.disjointUnionComponentInl_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInl_mem_leftComponents
    left.incidence right.incidence _

@[simp] theorem not_portInDisjointUnionLeftComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : right.incidence.Port) :
    ¬ (disjointUnionData left right bounds_eq).PortInMoleculeComponents
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inrPort left.incidence right.incidence port) := by
  unfold PortInMoleculeComponents EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        ((RawIncidence.disjointUnion left.incidence right.incidence).portEdge
          (RawIncidence.inrPort left.incidence right.incidence port)) ∉
    RawIncidence.disjointUnionLeftComponents left.incidence right.incidence
  rw [RawIncidence.disjointUnion_portEdge_inr,
    ← RawIncidence.disjointUnionComponentInr_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInr_not_mem_leftComponents
    left.incidence right.incidence _

@[simp] theorem portInDisjointUnionRightComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : right.incidence.Port) :
    (disjointUnionData left right bounds_eq).PortInMoleculeComponents
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inrPort left.incidence right.incidence port) := by
  unfold PortInMoleculeComponents EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        ((RawIncidence.disjointUnion left.incidence right.incidence).portEdge
          (RawIncidence.inrPort left.incidence right.incidence port)) ∈
    RawIncidence.disjointUnionRightComponents left.incidence right.incidence
  rw [RawIncidence.disjointUnion_portEdge_inr,
    ← RawIncidence.disjointUnionComponentInr_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInr_mem_rightComponents
    left.incidence right.incidence _

@[simp] theorem not_portInDisjointUnionRightComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : left.incidence.Port) :
    ¬ (disjointUnionData left right bounds_eq).PortInMoleculeComponents
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inlPort left.incidence right.incidence port) := by
  unfold PortInMoleculeComponents EdgeInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfEdge
        ((RawIncidence.disjointUnion left.incidence right.incidence).portEdge
          (RawIncidence.inlPort left.incidence right.incidence port)) ∉
    RawIncidence.disjointUnionRightComponents left.incidence right.incidence
  rw [RawIncidence.disjointUnion_portEdge_inl,
    ← RawIncidence.disjointUnionComponentInl_componentOfEdge]
  exact RawIncidence.disjointUnionComponentInl_not_mem_rightComponents
    left.incidence right.incidence _

@[simp] theorem atomInDisjointUnionLeftComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.AtomsHaveTwoBottomPorts)
    (atom : left.incidence.Atom) :
    (disjointUnionData left right bounds_eq).AtomInMoleculeComponents
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inlAtom left.incidence right.incidence atom) := by
  let port := (left.incidence.bottomPortPair hleft atom).first
  refine ⟨RawIncidence.inlEdge left.incidence right.incidence
      (left.incidence.portEdge port), .bottom, ?_, ?_⟩
  · exact edgeInDisjointUnionLeftComponents_inl left right bounds_eq _
  · exact RawIncidence.disjointUnion_edgeAtAtomOnSide_inl
      left.incidence right.incidence
      (RawIncidence.edgeAtAtomOnBottom_portEdge
        (left.incidence.bottomPortPair hleft atom).first_mem)

@[simp] theorem not_atomInDisjointUnionLeftComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (atom : right.incidence.Atom) :
    ¬ (disjointUnionData left right bounds_eq).AtomInMoleculeComponents
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inrAtom left.incidence right.incidence atom) := by
  rintro ⟨edge, side, hselected, hincidence⟩
  apply RawIncidence.disjointUnion_edge_cases left.incidence right.incidence
    (fun edge =>
      (disjointUnionData left right bounds_eq).EdgeInMoleculeComponents
          (disjointUnionDataLeftComponents left right bounds_eq) edge →
      (disjointUnionData left right bounds_eq).incidence.EdgeAtAtomOnSide
          (RawIncidence.inrAtom left.incidence right.incidence atom)
          side edge → False)
  · intro source _ sourceIncidence
    exact RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inr_inl
      left.incidence right.incidence atom side source sourceIncidence
  · intro source sourceSelected _
    exact not_edgeInDisjointUnionLeftComponents_inr
      left right bounds_eq source sourceSelected
  · exact hselected
  · exact hincidence

@[simp] theorem atomInDisjointUnionRightComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hright : right.incidence.AtomsHaveTwoBottomPorts)
    (atom : right.incidence.Atom) :
    (disjointUnionData left right bounds_eq).AtomInMoleculeComponents
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inrAtom left.incidence right.incidence atom) := by
  let port := (right.incidence.bottomPortPair hright atom).first
  refine ⟨RawIncidence.inrEdge left.incidence right.incidence
      (right.incidence.portEdge port), .bottom, ?_, ?_⟩
  · exact edgeInDisjointUnionRightComponents_inr left right bounds_eq _
  · exact RawIncidence.disjointUnion_edgeAtAtomOnSide_inr
      left.incidence right.incidence
      (RawIncidence.edgeAtAtomOnBottom_portEdge
        (right.incidence.bottomPortPair hright atom).first_mem)

@[simp] theorem not_atomInDisjointUnionRightComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (atom : left.incidence.Atom) :
    ¬ (disjointUnionData left right bounds_eq).AtomInMoleculeComponents
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inlAtom left.incidence right.incidence atom) := by
  rintro ⟨edge, side, hselected, hincidence⟩
  apply RawIncidence.disjointUnion_edge_cases left.incidence right.incidence
    (fun edge =>
      (disjointUnionData left right bounds_eq).EdgeInMoleculeComponents
          (disjointUnionDataRightComponents left right bounds_eq) edge →
      (disjointUnionData left right bounds_eq).incidence.EdgeAtAtomOnSide
          (RawIncidence.inlAtom left.incidence right.incidence atom)
          side edge → False)
  · intro source sourceSelected _
    exact not_edgeInDisjointUnionRightComponents_inl
      left right bounds_eq source sourceSelected
  · intro source _ sourceIncidence
    exact RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inl_inr
      left.incidence right.incidence atom side source sourceIncidence
  · exact hselected
  · exact hincidence

@[simp] theorem lineInDisjointUnionLeftComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed)
    (line : left.incidence.Line) :
    (disjointUnionData left right bounds_eq).LineInMoleculeComponents
      (RawIncidence.disjointUnionLineEndWellFormed
        left.incidence right.incidence hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inlLine left.incidence right.incidence line) := by
  unfold LineInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfLine
        (RawIncidence.disjointUnionLineEndWellFormed
          left.incidence right.incidence hleft hright)
        (RawIncidence.inlLine left.incidence right.incidence line) ∈
    RawIncidence.disjointUnionLeftComponents left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
      left.incidence right.incidence hleft hright line,
    RawIncidence.disjointUnionComponentEquiv_inl]
  exact RawIncidence.disjointUnionComponentInl_mem_leftComponents
    left.incidence right.incidence
      (left.incidence.moleculeComponentOfLine hleft line)

@[simp] theorem not_lineInDisjointUnionLeftComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed)
    (line : right.incidence.Line) :
    ¬ (disjointUnionData left right bounds_eq).LineInMoleculeComponents
      (RawIncidence.disjointUnionLineEndWellFormed
        left.incidence right.incidence hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq)
      (RawIncidence.inrLine left.incidence right.incidence line) := by
  unfold LineInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfLine
        (RawIncidence.disjointUnionLineEndWellFormed
          left.incidence right.incidence hleft hright)
        (RawIncidence.inrLine left.incidence right.incidence line) ∉
    RawIncidence.disjointUnionLeftComponents left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
      left.incidence right.incidence hleft hright line,
    RawIncidence.disjointUnionComponentEquiv_inr]
  exact RawIncidence.disjointUnionComponentInr_not_mem_leftComponents
    left.incidence right.incidence
      (right.incidence.moleculeComponentOfLine hright line)

@[simp] theorem lineInDisjointUnionRightComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed)
    (line : right.incidence.Line) :
    (disjointUnionData left right bounds_eq).LineInMoleculeComponents
      (RawIncidence.disjointUnionLineEndWellFormed
        left.incidence right.incidence hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inrLine left.incidence right.incidence line) := by
  unfold LineInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfLine
        (RawIncidence.disjointUnionLineEndWellFormed
          left.incidence right.incidence hleft hright)
        (RawIncidence.inrLine left.incidence right.incidence line) ∈
    RawIncidence.disjointUnionRightComponents left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
      left.incidence right.incidence hleft hright line,
    RawIncidence.disjointUnionComponentEquiv_inr]
  exact RawIncidence.disjointUnionComponentInr_mem_rightComponents
    left.incidence right.incidence
      (right.incidence.moleculeComponentOfLine hright line)

@[simp] theorem not_lineInDisjointUnionRightComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed)
    (line : left.incidence.Line) :
    ¬ (disjointUnionData left right bounds_eq).LineInMoleculeComponents
      (RawIncidence.disjointUnionLineEndWellFormed
        left.incidence right.incidence hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq)
      (RawIncidence.inlLine left.incidence right.incidence line) := by
  unfold LineInMoleculeComponents
  change (RawIncidence.disjointUnion left.incidence right.incidence).moleculeComponentOfLine
        (RawIncidence.disjointUnionLineEndWellFormed
          left.incidence right.incidence hleft hright)
        (RawIncidence.inlLine left.incidence right.incidence line) ∉
    RawIncidence.disjointUnionRightComponents left.incidence right.incidence
  rw [← RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
      left.incidence right.incidence hleft hright line,
    RawIncidence.disjointUnionComponentEquiv_inl]
  exact RawIncidence.disjointUnionComponentInl_not_mem_rightComponents
    left.incidence right.incidence
      (left.incidence.moleculeComponentOfLine hleft line)

@[simp] theorem initialLinkInternalToDisjointUnionLeftComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : left.incidence.Link) :
    (disjointUnionData left right bounds_eq)
      |>.InitialLinkInternalToMoleculeComponents
        (disjointUnionDataLeftComponents left right bounds_eq)
        (RawIncidence.inlLink left.incidence right.incidence link) := by
  intro endEdge hincident
  change (disjointUnionLinks left right).EndIncident
      (RawIncidence.inlLink left.incidence right.incidence link) endEdge
    at hincident
  rw [InitialLinkData.EndIncident, disjointUnionLinks_linkEnds_inl,
    Sym2.mem_map] at hincident
  rcases hincident with ⟨sourceEnd, _, rfl⟩
  exact edgeInDisjointUnionLeftComponents_inl
    left right bounds_eq sourceEnd.1

@[simp] theorem not_initialLinkInternalToDisjointUnionLeftComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : right.incidence.Link) :
    ¬ ((disjointUnionData left right bounds_eq)
      |>.InitialLinkInternalToMoleculeComponents
        (disjointUnionDataLeftComponents left right bounds_eq)
        (RawIncidence.inrLink left.incidence right.incidence link)) := by
  intro hinternal
  induction hends : right.links.linkEnds link using Sym2.inductionOn with
  | _ first second =>
      have hincident : (disjointUnionData left right bounds_eq).links.EndIncident
          (RawIncidence.inrLink left.incidence right.incidence link)
          (RawIncidence.inrBottomEnd left.incidence right.incidence first) := by
        change (disjointUnionLinks left right).EndIncident
          (RawIncidence.inrLink left.incidence right.incidence link)
          (RawIncidence.inrBottomEnd left.incidence right.incidence first)
        rw [InitialLinkData.EndIncident, disjointUnionLinks_linkEnds_inr,
          hends, Sym2.mem_map]
        exact ⟨first, by simp, rfl⟩
      have hselected := hinternal
        (RawIncidence.inrBottomEnd left.incidence right.incidence first)
        hincident
      exact not_edgeInDisjointUnionLeftComponents_inr
        left right bounds_eq first.1 hselected

@[simp] theorem initialLinkInternalToDisjointUnionRightComponents_inr
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : right.incidence.Link) :
    (disjointUnionData left right bounds_eq)
      |>.InitialLinkInternalToMoleculeComponents
        (disjointUnionDataRightComponents left right bounds_eq)
        (RawIncidence.inrLink left.incidence right.incidence link) := by
  intro endEdge hincident
  change (disjointUnionLinks left right).EndIncident
      (RawIncidence.inrLink left.incidence right.incidence link) endEdge
    at hincident
  rw [InitialLinkData.EndIncident, disjointUnionLinks_linkEnds_inr,
    Sym2.mem_map] at hincident
  rcases hincident with ⟨sourceEnd, _, rfl⟩
  exact edgeInDisjointUnionRightComponents_inr
    left right bounds_eq sourceEnd.1

@[simp] theorem not_initialLinkInternalToDisjointUnionRightComponents_inl
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : left.incidence.Link) :
    ¬ ((disjointUnionData left right bounds_eq)
      |>.InitialLinkInternalToMoleculeComponents
        (disjointUnionDataRightComponents left right bounds_eq)
        (RawIncidence.inlLink left.incidence right.incidence link)) := by
  intro hinternal
  induction hends : left.links.linkEnds link using Sym2.inductionOn with
  | _ first second =>
      have hincident : (disjointUnionData left right bounds_eq).links.EndIncident
          (RawIncidence.inlLink left.incidence right.incidence link)
          (RawIncidence.inlBottomEnd left.incidence right.incidence first) := by
        change (disjointUnionLinks left right).EndIncident
          (RawIncidence.inlLink left.incidence right.incidence link)
          (RawIncidence.inlBottomEnd left.incidence right.incidence first)
        rw [InitialLinkData.EndIncident, disjointUnionLinks_linkEnds_inl,
          hends, Sym2.mem_map]
        exact ⟨first, by simp, rfl⟩
      have hselected := hinternal
        (RawIncidence.inlBottomEnd left.incidence right.incidence first)
        hincident
      exact not_edgeInDisjointUnionRightComponents_inl
        left right bounds_eq first.1 hselected

/-! ## Retained-carrier recovery equivalences -/

/-- Left atoms are exactly the atoms retained by restricting the union to
its left complete components. -/
def disjointUnionLeftRestrictionAtomEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.AtomsHaveTwoBottomPorts) :
    left.incidence.Atom ≃
      ComponentRestrictionAtom (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun atom => ⟨RawIncidence.inlAtom left.incidence right.incidence atom, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_atomsInMoleculeComponents_iff]
      exact atomInDisjointUnionLeftComponents_inl
        left right bounds_eq hleft atom⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inlAtom left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionAtomEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl atom =>
          exact ⟨atom, Subtype.ext hsource⟩
      | inr atom =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_atomsInMoleculeComponents_iff
              (disjointUnionDataLeftComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_atomInDisjointUnionLeftComponents_inr
              left right bounds_eq atom hselected)⟩

@[simp] theorem disjointUnionLeftRestrictionAtomEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.AtomsHaveTwoBottomPorts)
    (atom : left.incidence.Atom) :
    (disjointUnionLeftRestrictionAtomEquiv
      left right bounds_eq hleft atom).1 =
      RawIncidence.inlAtom left.incidence right.incidence atom :=
  rfl

/-- Left edges are exactly the edges retained by restricting the union to
its left complete components. -/
def disjointUnionLeftRestrictionEdgeEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    left.incidence.Edge ≃
      ComponentRestrictionEdge (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun edge => ⟨RawIncidence.inlEdge left.incidence right.incidence edge, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_edgesInMoleculeComponents_iff]
      exact edgeInDisjointUnionLeftComponents_inl
        left right bounds_eq edge⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inlEdge left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl edge =>
          exact ⟨edge, Subtype.ext hsource⟩
      | inr edge =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_edgesInMoleculeComponents_iff
              (disjointUnionDataLeftComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_edgeInDisjointUnionLeftComponents_inr
              left right bounds_eq edge hselected)⟩

@[simp] theorem disjointUnionLeftRestrictionEdgeEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (edge : left.incidence.Edge) :
    (disjointUnionLeftRestrictionEdgeEquiv left right bounds_eq edge).1 =
      RawIncidence.inlEdge left.incidence right.incidence edge :=
  rfl

/-- Left ports are exactly the ports retained by restricting the union to
its left complete components. -/
def disjointUnionLeftRestrictionPortEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    left.incidence.Port ≃
      ComponentRestrictionPort (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun port => ⟨RawIncidence.inlPort left.incidence right.incidence port, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_portsInMoleculeComponents_iff]
      exact portInDisjointUnionLeftComponents_inl
        left right bounds_eq port⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inlPort left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionPortEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl port =>
          exact ⟨port, Subtype.ext hsource⟩
      | inr port =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_portsInMoleculeComponents_iff
              (disjointUnionDataLeftComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_portInDisjointUnionLeftComponents_inr
              left right bounds_eq port hselected)⟩

@[simp] theorem disjointUnionLeftRestrictionPortEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : left.incidence.Port) :
    (disjointUnionLeftRestrictionPortEquiv left right bounds_eq port).1 =
      RawIncidence.inlPort left.incidence right.incidence port :=
  rfl

/-- Left particle lines are exactly the lines retained by restricting the
union to its left complete components. -/
def disjointUnionLeftRestrictionLineEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed) :
    left.incidence.Line ≃
      ComponentRestrictionLine (disjointUnionData left right bounds_eq)
        (RawIncidence.disjointUnionLineEndWellFormed
          left.incidence right.incidence hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun line => ⟨RawIncidence.inlLine left.incidence right.incidence line, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_linesInMoleculeComponents_iff]
      exact lineInDisjointUnionLeftComponents_inl
        left right bounds_eq hleft hright line⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inlLine left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionLineEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl line =>
          exact ⟨line, Subtype.ext hsource⟩
      | inr line =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_linesInMoleculeComponents_iff
              (RawIncidence.disjointUnionLineEndWellFormed
                left.incidence right.incidence hleft hright)
              (disjointUnionDataLeftComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_lineInDisjointUnionLeftComponents_inr
              left right bounds_eq hleft hright line hselected)⟩

@[simp] theorem disjointUnionLeftRestrictionLineEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed)
    (line : left.incidence.Line) :
    (disjointUnionLeftRestrictionLineEquiv
      left right bounds_eq hleft hright line).1 =
      RawIncidence.inlLine left.incidence right.incidence line :=
  rfl

/-- Left initial links are exactly the internal links retained by restricting
the union to its left complete components. -/
def disjointUnionLeftRestrictionLinkEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    left.incidence.Link ≃
      ComponentRestrictionLink (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun link => ⟨RawIncidence.inlLink left.incidence right.incidence link, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_initialLinksInternalToMoleculeComponents_iff]
      exact initialLinkInternalToDisjointUnionLeftComponents_inl
        left right bounds_eq link⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inlLink left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionLinkEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl link =>
          exact ⟨link, Subtype.ext hsource⟩
      | inr link =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_initialLinksInternalToMoleculeComponents_iff
              (disjointUnionDataLeftComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_initialLinkInternalToDisjointUnionLeftComponents_inr
              left right bounds_eq link hselected)⟩

@[simp] theorem disjointUnionLeftRestrictionLinkEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : left.incidence.Link) :
    (disjointUnionLeftRestrictionLinkEquiv left right bounds_eq link).1 =
      RawIncidence.inlLink left.incidence right.incidence link :=
  rfl

/-- Right atoms are exactly the atoms retained by restricting the union to
its right complete components. -/
def disjointUnionRightRestrictionAtomEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hright : right.incidence.AtomsHaveTwoBottomPorts) :
    right.incidence.Atom ≃
      ComponentRestrictionAtom (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun atom => ⟨RawIncidence.inrAtom left.incidence right.incidence atom, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_atomsInMoleculeComponents_iff]
      exact atomInDisjointUnionRightComponents_inr
        left right bounds_eq hright atom⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inrAtom left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionAtomEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl atom =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_atomsInMoleculeComponents_iff
              (disjointUnionDataRightComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_atomInDisjointUnionRightComponents_inl
              left right bounds_eq atom hselected)
      | inr atom =>
          exact ⟨atom, Subtype.ext hsource⟩⟩

@[simp] theorem disjointUnionRightRestrictionAtomEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hright : right.incidence.AtomsHaveTwoBottomPorts)
    (atom : right.incidence.Atom) :
    (disjointUnionRightRestrictionAtomEquiv
      left right bounds_eq hright atom).1 =
      RawIncidence.inrAtom left.incidence right.incidence atom :=
  rfl

/-- Right edges are exactly the edges retained by restricting the union to
its right complete components. -/
def disjointUnionRightRestrictionEdgeEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    right.incidence.Edge ≃
      ComponentRestrictionEdge (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun edge => ⟨RawIncidence.inrEdge left.incidence right.incidence edge, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_edgesInMoleculeComponents_iff]
      exact edgeInDisjointUnionRightComponents_inr
        left right bounds_eq edge⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inrEdge left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionEdgeEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl edge =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_edgesInMoleculeComponents_iff
              (disjointUnionDataRightComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_edgeInDisjointUnionRightComponents_inl
              left right bounds_eq edge hselected)
      | inr edge =>
          exact ⟨edge, Subtype.ext hsource⟩⟩

@[simp] theorem disjointUnionRightRestrictionEdgeEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (edge : right.incidence.Edge) :
    (disjointUnionRightRestrictionEdgeEquiv left right bounds_eq edge).1 =
      RawIncidence.inrEdge left.incidence right.incidence edge :=
  rfl

/-- Right ports are exactly the ports retained by restricting the union to
its right complete components. -/
def disjointUnionRightRestrictionPortEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    right.incidence.Port ≃
      ComponentRestrictionPort (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun port => ⟨RawIncidence.inrPort left.incidence right.incidence port, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_portsInMoleculeComponents_iff]
      exact portInDisjointUnionRightComponents_inr
        left right bounds_eq port⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inrPort left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionPortEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl port =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_portsInMoleculeComponents_iff
              (disjointUnionDataRightComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_portInDisjointUnionRightComponents_inl
              left right bounds_eq port hselected)
      | inr port =>
          exact ⟨port, Subtype.ext hsource⟩⟩

@[simp] theorem disjointUnionRightRestrictionPortEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : right.incidence.Port) :
    (disjointUnionRightRestrictionPortEquiv left right bounds_eq port).1 =
      RawIncidence.inrPort left.incidence right.incidence port :=
  rfl

/-- Right particle lines are exactly the lines retained by restricting the
union to its right complete components. -/
def disjointUnionRightRestrictionLineEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed) :
    right.incidence.Line ≃
      ComponentRestrictionLine (disjointUnionData left right bounds_eq)
        (RawIncidence.disjointUnionLineEndWellFormed
          left.incidence right.incidence hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun line => ⟨RawIncidence.inrLine left.incidence right.incidence line, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_linesInMoleculeComponents_iff]
      exact lineInDisjointUnionRightComponents_inr
        left right bounds_eq hleft hright line⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inrLine left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionLineEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl line =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_linesInMoleculeComponents_iff
              (RawIncidence.disjointUnionLineEndWellFormed
                left.incidence right.incidence hleft hright)
              (disjointUnionDataRightComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_lineInDisjointUnionRightComponents_inl
              left right bounds_eq hleft hright line hselected)
      | inr line =>
          exact ⟨line, Subtype.ext hsource⟩⟩

@[simp] theorem disjointUnionRightRestrictionLineEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.LineEndWellFormed)
    (hright : right.incidence.LineEndWellFormed)
    (line : right.incidence.Line) :
    (disjointUnionRightRestrictionLineEquiv
      left right bounds_eq hleft hright line).1 =
      RawIncidence.inrLine left.incidence right.incidence line :=
  rfl

/-- Right initial links are exactly the internal links retained by
restricting the union to its right complete components. -/
def disjointUnionRightRestrictionLinkEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds) :
    right.incidence.Link ≃
      ComponentRestrictionLink (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq) :=
  Equiv.ofBijective
    (fun link => ⟨RawIncidence.inrLink left.incidence right.incidence link, by
      rw [(disjointUnionData left right bounds_eq)
        |>.mem_initialLinksInternalToMoleculeComponents_iff]
      exact initialLinkInternalToDisjointUnionRightComponents_inr
        left right bounds_eq link⟩)
    ⟨by
      intro first second h
      exact (RawIncidence.inrLink left.incidence right.incidence).injective
        (congrArg Subtype.val h),
    by
      intro target
      obtain ⟨source, hsource⟩ :=
        (RawIncidence.disjointUnionLinkEquiv
          left.incidence right.incidence).surjective target.1
      cases source with
      | inl link =>
          have hselected := ((disjointUnionData left right bounds_eq)
            |>.mem_initialLinksInternalToMoleculeComponents_iff
              (disjointUnionDataRightComponents left right bounds_eq)
              target.1).mp target.2
          rw [← hsource] at hselected
          exact False.elim
            (not_initialLinkInternalToDisjointUnionRightComponents_inl
              left right bounds_eq link hselected)
      | inr link =>
          exact ⟨link, Subtype.ext hsource⟩⟩

@[simp] theorem disjointUnionRightRestrictionLinkEquiv_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : right.incidence.Link) :
    (disjointUnionRightRestrictionLinkEquiv left right bounds_eq link).1 =
      RawIncidence.inrLink left.incidence right.incidence link :=
  rfl

@[simp] theorem disjointUnionLeftRestrictionPortEquiv_edge
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : left.incidence.Port) :
    (disjointUnionLeftRestrictionPortEquiv
      left right bounds_eq port).edge =
      disjointUnionLeftRestrictionEdgeEquiv
        left right bounds_eq (left.incidence.portEdge port) := by
  apply Subtype.ext
  change (RawIncidence.disjointUnion left.incidence right.incidence).portEdge
      (RawIncidence.inlPort left.incidence right.incidence port) =
    RawIncidence.inlEdge left.incidence right.incidence
      (left.incidence.portEdge port)
  exact RawIncidence.disjointUnion_portEdge_inl
    left.incidence right.incidence port

@[simp] theorem disjointUnionLeftRestrictionPortEquiv_atom
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.incidence.AtomsHaveTwoBottomPorts)
    (port : left.incidence.Port) :
    (disjointUnionLeftRestrictionPortEquiv
      left right bounds_eq port).atom =
      disjointUnionLeftRestrictionAtomEquiv
        left right bounds_eq hleft (left.incidence.portAtom port) := by
  apply Subtype.ext
  change (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
      (RawIncidence.inlPort left.incidence right.incidence port) =
    RawIncidence.inlAtom left.incidence right.incidence
      (left.incidence.portAtom port)
  exact RawIncidence.disjointUnion_portAtom_inl
    left.incidence right.incidence port

@[simp] theorem disjointUnionLeftRestrictionEdgeEquiv_line
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (edge : left.incidence.Edge) :
    (disjointUnionLeftRestrictionEdgeEquiv left right bounds_eq edge).line
        (disjointUnionData_wellFormed
          left right bounds_eq hleft hright) =
      disjointUnionLeftRestrictionLineEquiv left right bounds_eq
        hleft.lineEndWellFormed hright.lineEndWellFormed
        (left.incidence.lineOfEdge edge) := by
  apply Subtype.ext
  change (RawIncidence.disjointUnion left.incidence right.incidence).lineOfEdge
      (RawIncidence.inlEdge left.incidence right.incidence edge) =
    RawIncidence.inlLine left.incidence right.incidence
      (left.incidence.lineOfEdge edge)
  exact RawIncidence.disjointUnion_lineOfEdge_inl
    left.incidence right.incidence edge

@[simp] theorem disjointUnionRightRestrictionPortEquiv_edge
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (port : right.incidence.Port) :
    (disjointUnionRightRestrictionPortEquiv
      left right bounds_eq port).edge =
      disjointUnionRightRestrictionEdgeEquiv
        left right bounds_eq (right.incidence.portEdge port) := by
  apply Subtype.ext
  change (RawIncidence.disjointUnion left.incidence right.incidence).portEdge
      (RawIncidence.inrPort left.incidence right.incidence port) =
    RawIncidence.inrEdge left.incidence right.incidence
      (right.incidence.portEdge port)
  exact RawIncidence.disjointUnion_portEdge_inr
    left.incidence right.incidence port

@[simp] theorem disjointUnionRightRestrictionPortEquiv_atom
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hright : right.incidence.AtomsHaveTwoBottomPorts)
    (port : right.incidence.Port) :
    (disjointUnionRightRestrictionPortEquiv
      left right bounds_eq port).atom =
      disjointUnionRightRestrictionAtomEquiv
        left right bounds_eq hright (right.incidence.portAtom port) := by
  apply Subtype.ext
  change (RawIncidence.disjointUnion left.incidence right.incidence).portAtom
      (RawIncidence.inrPort left.incidence right.incidence port) =
    RawIncidence.inrAtom left.incidence right.incidence
      (right.incidence.portAtom port)
  exact RawIncidence.disjointUnion_portAtom_inr
    left.incidence right.incidence port

@[simp] theorem disjointUnionRightRestrictionEdgeEquiv_line
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (edge : right.incidence.Edge) :
    (disjointUnionRightRestrictionEdgeEquiv left right bounds_eq edge).line
        (disjointUnionData_wellFormed
          left right bounds_eq hleft hright) =
      disjointUnionRightRestrictionLineEquiv left right bounds_eq
        hleft.lineEndWellFormed hright.lineEndWellFormed
        (right.incidence.lineOfEdge edge) := by
  apply Subtype.ext
  change (RawIncidence.disjointUnion left.incidence right.incidence).lineOfEdge
      (RawIncidence.inrEdge left.incidence right.incidence edge) =
    RawIncidence.inrLine left.incidence right.incidence
      (right.incidence.lineOfEdge edge)
  exact RawIncidence.disjointUnion_lineOfEdge_inr
    left.incidence right.incidence edge

/-! ## Canonically named incidence recovery -/

/-- The canonically named restriction to the left component image is exactly
the left raw incidence structure, up to carrier renaming. -/
def disjointUnionLeftRestrictionIncidenceIso
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    RawIncidenceIso left.incidence
      (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)) where
  atomEquiv :=
    (disjointUnionLeftRestrictionAtomEquiv left right bounds_eq
      hleft.atomsHaveTwoBottomPorts).trans
      (componentRestrictionAtomNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq))
  edgeEquiv :=
    (disjointUnionLeftRestrictionEdgeEquiv left right bounds_eq).trans
      (componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq))
  portEquiv :=
    (disjointUnionLeftRestrictionPortEquiv left right bounds_eq).trans
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq))
  lineEquiv :=
    (disjointUnionLeftRestrictionLineEquiv left right bounds_eq
      hleft.lineEndWellFormed hright.lineEndWellFormed).trans
      (componentRestrictionLineNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq))
  linkEquiv :=
    (disjointUnionLeftRestrictionLinkEquiv left right bounds_eq).trans
      (componentRestrictionLinkNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq))
  atomKind_map atom := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).atomKind
      (componentRestrictionAtomNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionAtomEquiv left right bounds_eq
          hleft.atomsHaveTwoBottomPorts atom)) = left.incidence.atomKind atom
    rw [ComponentRestrictionConstruction.atomKind_naming]
    exact RawIncidence.disjointUnion_atomKind_inl
      left.incidence right.incidence atom
  edgeForm_map edge := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).edgeForm
      (componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionEdgeEquiv
          left right bounds_eq edge)) = left.incidence.edgeForm edge
    rw [ComponentRestrictionConstruction.edgeForm_naming]
    exact RawIncidence.disjointUnion_edgeForm_inl
      left.incidence right.incidence edge
  portEdge_map port := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).portEdge
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionPortEquiv left right bounds_eq port)) =
      componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionEdgeEquiv left right bounds_eq
          (left.incidence.portEdge port))
    rw [ComponentRestrictionConstruction.portEdge_naming]
    apply congrArg (componentRestrictionEdgeNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionDataLeftComponents left right bounds_eq))
    exact disjointUnionLeftRestrictionPortEquiv_edge
      left right bounds_eq port
  portAtom_map port := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).portAtom
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionPortEquiv left right bounds_eq port)) =
      componentRestrictionAtomNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionAtomEquiv left right bounds_eq
          hleft.atomsHaveTwoBottomPorts (left.incidence.portAtom port))
    rw [ComponentRestrictionConstruction.portAtom_naming]
    apply congrArg (componentRestrictionAtomNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionDataLeftComponents left right bounds_eq))
    exact disjointUnionLeftRestrictionPortEquiv_atom
      left right bounds_eq hleft.atomsHaveTwoBottomPorts port
  portSide_map port := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).portSide
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionPortEquiv left right bounds_eq port)) =
      left.incidence.portSide port
    rw [ComponentRestrictionConstruction.portSide_naming]
    exact RawIncidence.disjointUnion_portSide_inl
      left.incidence right.incidence port
  lineOfEdge_map edge := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).lineOfEdge
      (componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionEdgeEquiv left right bounds_eq edge)) =
      componentRestrictionLineNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionLineEquiv left right bounds_eq
          hleft.lineEndWellFormed hright.lineEndWellFormed
          (left.incidence.lineOfEdge edge))
    rw [ComponentRestrictionConstruction.lineOfEdge_naming]
    apply congrArg (componentRestrictionLineNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq))
    exact disjointUnionLeftRestrictionEdgeEquiv_line
      left right bounds_eq hleft hright edge

/-- The canonically named restriction to the right component image is
exactly the right raw incidence structure, up to carrier renaming. -/
def disjointUnionRightRestrictionIncidenceIso
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    RawIncidenceIso right.incidence
      (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)) where
  atomEquiv :=
    (disjointUnionRightRestrictionAtomEquiv left right bounds_eq
      hright.atomsHaveTwoBottomPorts).trans
      (componentRestrictionAtomNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq))
  edgeEquiv :=
    (disjointUnionRightRestrictionEdgeEquiv left right bounds_eq).trans
      (componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq))
  portEquiv :=
    (disjointUnionRightRestrictionPortEquiv left right bounds_eq).trans
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq))
  lineEquiv :=
    (disjointUnionRightRestrictionLineEquiv left right bounds_eq
      hleft.lineEndWellFormed hright.lineEndWellFormed).trans
      (componentRestrictionLineNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq))
  linkEquiv :=
    (disjointUnionRightRestrictionLinkEquiv left right bounds_eq).trans
      (componentRestrictionLinkNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq))
  atomKind_map atom := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).atomKind
      (componentRestrictionAtomNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionAtomEquiv left right bounds_eq
          hright.atomsHaveTwoBottomPorts atom)) = right.incidence.atomKind atom
    rw [ComponentRestrictionConstruction.atomKind_naming]
    exact RawIncidence.disjointUnion_atomKind_inr
      left.incidence right.incidence atom
  edgeForm_map edge := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).edgeForm
      (componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionEdgeEquiv
          left right bounds_eq edge)) = right.incidence.edgeForm edge
    rw [ComponentRestrictionConstruction.edgeForm_naming]
    exact RawIncidence.disjointUnion_edgeForm_inr
      left.incidence right.incidence edge
  portEdge_map port := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).portEdge
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionPortEquiv left right bounds_eq port)) =
      componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionEdgeEquiv left right bounds_eq
          (right.incidence.portEdge port))
    rw [ComponentRestrictionConstruction.portEdge_naming]
    apply congrArg (componentRestrictionEdgeNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionDataRightComponents left right bounds_eq))
    exact disjointUnionRightRestrictionPortEquiv_edge
      left right bounds_eq port
  portAtom_map port := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).portAtom
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionPortEquiv left right bounds_eq port)) =
      componentRestrictionAtomNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionAtomEquiv left right bounds_eq
          hright.atomsHaveTwoBottomPorts (right.incidence.portAtom port))
    rw [ComponentRestrictionConstruction.portAtom_naming]
    apply congrArg (componentRestrictionAtomNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionDataRightComponents left right bounds_eq))
    exact disjointUnionRightRestrictionPortEquiv_atom
      left right bounds_eq hright.atomsHaveTwoBottomPorts port
  portSide_map port := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).portSide
      (componentRestrictionPortNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionPortEquiv left right bounds_eq port)) =
      right.incidence.portSide port
    rw [ComponentRestrictionConstruction.portSide_naming]
    exact RawIncidence.disjointUnion_portSide_inr
      left.incidence right.incidence port
  lineOfEdge_map edge := by
    change (componentRestrictionIncidence
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).lineOfEdge
      (componentRestrictionEdgeNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionEdgeEquiv left right bounds_eq edge)) =
      componentRestrictionLineNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionLineEquiv left right bounds_eq
          hleft.lineEndWellFormed hright.lineEndWellFormed
          (right.incidence.lineOfEdge edge))
    rw [ComponentRestrictionConstruction.lineOfEdge_naming]
    apply congrArg (componentRestrictionLineNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq))
    exact disjointUnionRightRestrictionEdgeEquiv_line
      left right bounds_eq hleft hright edge

@[simp] theorem disjointUnionLeftRestrictionIncidenceIso_lineEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (line : left.incidence.Line) :
    (disjointUnionLeftRestrictionIncidenceIso
      left right bounds_eq hleft hright).lineEquiv line =
      componentRestrictionLineNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionLineEquiv left right bounds_eq
          hleft.lineEndWellFormed hright.lineEndWellFormed line) :=
  rfl

@[simp] theorem disjointUnionLeftRestrictionIncidenceIso_lineEquiv_source
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (line : left.incidence.Line) :
    ((componentRestrictionLineNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq)).symm
      ((disjointUnionLeftRestrictionIncidenceIso
        left right bounds_eq hleft hright).lineEquiv line)).1 =
      RawIncidence.inlLine left.incidence right.incidence line := by
  rw [disjointUnionLeftRestrictionIncidenceIso_lineEquiv,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem disjointUnionRightRestrictionIncidenceIso_lineEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (line : right.incidence.Line) :
    (disjointUnionRightRestrictionIncidenceIso
      left right bounds_eq hleft hright).lineEquiv line =
      componentRestrictionLineNaming
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionLineEquiv left right bounds_eq
          hleft.lineEndWellFormed hright.lineEndWellFormed line) :=
  rfl

@[simp] theorem disjointUnionRightRestrictionIncidenceIso_lineEquiv_source
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (line : right.incidence.Line) :
    ((componentRestrictionLineNaming
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq)).symm
      ((disjointUnionRightRestrictionIncidenceIso
        left right bounds_eq hleft hright).lineEquiv line)).1 =
      RawIncidence.inrLine left.incidence right.incidence line := by
  rw [disjointUnionRightRestrictionIncidenceIso_lineEquiv,
    Equiv.symm_apply_apply]
  rfl

/-- A left bottom end as a retained bottom end of the left-component
restriction. -/
def disjointUnionLeftRestrictionBottomEnd
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (endEdge : left.incidence.BottomEnd) :
    ComponentRestrictionBottomEnd (disjointUnionData left right bounds_eq)
      (disjointUnionDataLeftComponents left right bounds_eq) :=
  ⟨RawIncidence.inlBottomEnd left.incidence right.incidence endEdge,
    edgeInDisjointUnionLeftComponents_inl
      left right bounds_eq endEdge.1⟩

/-- A right bottom end as a retained bottom end of the right-component
restriction. -/
def disjointUnionRightRestrictionBottomEnd
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (endEdge : right.incidence.BottomEnd) :
    ComponentRestrictionBottomEnd (disjointUnionData left right bounds_eq)
      (disjointUnionDataRightComponents left right bounds_eq) :=
  ⟨RawIncidence.inrBottomEnd left.incidence right.incidence endEdge,
    edgeInDisjointUnionRightComponents_inr
      left right bounds_eq endEdge.1⟩

@[simp] theorem disjointUnionLeftRestrictionBottomEnd_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (endEdge : left.incidence.BottomEnd) :
    (disjointUnionLeftRestrictionBottomEnd
      left right bounds_eq endEdge).1 =
      RawIncidence.inlBottomEnd left.incidence right.incidence endEdge :=
  rfl

@[simp] theorem disjointUnionRightRestrictionBottomEnd_coe
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (endEdge : right.incidence.BottomEnd) :
    (disjointUnionRightRestrictionBottomEnd
      left right bounds_eq endEdge).1 =
      RawIncidence.inrBottomEnd left.incidence right.incidence endEdge :=
  rfl

/-- Retained left-link endpoints are exactly the injected source endpoints. -/
theorem disjointUnionLeftRestrictionLinkEquiv_linkEnds
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : left.incidence.Link) :
    (disjointUnionLeftRestrictionLinkEquiv
      left right bounds_eq link).linkEnds =
      Sym2.map (disjointUnionLeftRestrictionBottomEnd
        left right bounds_eq) (left.links.linkEnds link) := by
  apply sym2Map_injective (fun _ _ h => Subtype.ext h)
  rw [ComponentRestrictionLink.linkEnds_map_val]
  change (disjointUnionLinks left right).linkEnds
      (RawIncidence.inlLink left.incidence right.incidence link) = _
  rw [disjointUnionLinks_linkEnds_inl, Sym2.map_map]
  rfl

/-- Retained right-link endpoints are exactly the injected source endpoints. -/
theorem disjointUnionRightRestrictionLinkEquiv_linkEnds
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (link : right.incidence.Link) :
    (disjointUnionRightRestrictionLinkEquiv
      left right bounds_eq link).linkEnds =
      Sym2.map (disjointUnionRightRestrictionBottomEnd
        left right bounds_eq) (right.links.linkEnds link) := by
  apply sym2Map_injective (fun _ _ h => Subtype.ext h)
  rw [ComponentRestrictionLink.linkEnds_map_val]
  change (disjointUnionLinks left right).linkEnds
      (RawIncidence.inrLink left.incidence right.incidence link) = _
  rw [disjointUnionLinks_linkEnds_inr, Sym2.map_map]
  rfl

@[simp] theorem disjointUnionLeftRestrictionIncidenceIso_bottomEndEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (endEdge : left.incidence.BottomEnd) :
    (disjointUnionLeftRestrictionIncidenceIso
      left right bounds_eq hleft hright).bottomEndEquiv endEdge =
      ComponentRestrictionConstruction.bottomEndNaming
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)
        (disjointUnionLeftRestrictionBottomEnd
          left right bounds_eq endEdge) := by
  apply Subtype.ext
  rw [RawIncidenceIso.coe_bottomEndEquiv,
    ComponentRestrictionConstruction.bottomEndNaming_edge]
  rfl

@[simp] theorem disjointUnionRightRestrictionIncidenceIso_bottomEndEquiv
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (endEdge : right.incidence.BottomEnd) :
    (disjointUnionRightRestrictionIncidenceIso
      left right bounds_eq hleft hright).bottomEndEquiv endEdge =
      ComponentRestrictionConstruction.bottomEndNaming
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)
        (disjointUnionRightRestrictionBottomEnd
          left right bounds_eq endEdge) := by
  apply Subtype.ext
  rw [RawIncidenceIso.coe_bottomEndEquiv,
    ComponentRestrictionConstruction.bottomEndNaming_edge]
  rfl

/-! ## Canonically named data recovery -/

/-- Restricting the disjoint union to its left component image recovers the
left molecule data up to an exact structure isomorphism. -/
def disjointUnionLeftCanonicalRestrictionDataIso
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    MoleculeDataIso left
      (componentRestrictionData
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)) where
  incidenceIso := disjointUnionLeftRestrictionIncidenceIso
    left right bounds_eq hleft hright
  bounds_eq := rfl
  atomLayer_map atom := by
    change ((componentRestrictionData
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq)).layers.atomLayer
        (componentRestrictionAtomNaming
          (disjointUnionData left right bounds_eq)
          (disjointUnionDataLeftComponents left right bounds_eq)
          (disjointUnionLeftRestrictionAtomEquiv left right bounds_eq
            hleft.atomsHaveTwoBottomPorts atom))).1 =
      (left.layers.atomLayer atom).1
    rw [ComponentRestrictionConstruction.atomLayer_naming]
    exact congrArg Subtype.val
      (disjointUnionLayers_atomLayer_inl left right bounds_eq atom)
  startLayer_map line := by
    change ((componentRestrictionData
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq)).layers.startLayer
        (componentRestrictionLineNaming
          (disjointUnionData left right bounds_eq)
          (disjointUnionData_wellFormed left right bounds_eq hleft hright)
          (disjointUnionDataLeftComponents left right bounds_eq)
          (disjointUnionLeftRestrictionLineEquiv left right bounds_eq
            hleft.lineEndWellFormed hright.lineEndWellFormed line))).1 =
      (left.layers.startLayer line).1
    rw [ComponentRestrictionConstruction.startLayer_naming]
    exact congrArg Subtype.val
      (disjointUnionLayers_startLayer_inl left right bounds_eq line)
  finishLayer_map line := by
    change FinishLayer.exactCode
      ((componentRestrictionData
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataLeftComponents left right bounds_eq)).layers.finishLayer
          (componentRestrictionLineNaming
            (disjointUnionData left right bounds_eq)
            (disjointUnionData_wellFormed left right bounds_eq hleft hright)
            (disjointUnionDataLeftComponents left right bounds_eq)
            (disjointUnionLeftRestrictionLineEquiv left right bounds_eq
              hleft.lineEndWellFormed hright.lineEndWellFormed line))) =
      FinishLayer.exactCode (left.layers.finishLayer line)
    rw [ComponentRestrictionConstruction.finishLayer_naming]
    change FinishLayer.exactCode
      ((disjointUnionLayers left right bounds_eq).finishLayer
        (RawIncidence.inlLine left.incidence right.incidence line)) =
      FinishLayer.exactCode (left.layers.finishLayer line)
    rw [disjointUnionLayers_finishLayer_inl]
    rfl
  linkEnds_map link := by
    change (componentRestrictionData
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataLeftComponents left right bounds_eq)).links.linkEnds
        (componentRestrictionLinkNaming
          (disjointUnionData left right bounds_eq)
          (disjointUnionDataLeftComponents left right bounds_eq)
          (disjointUnionLeftRestrictionLinkEquiv
            left right bounds_eq link)) =
      Sym2.map
        (disjointUnionLeftRestrictionIncidenceIso
          left right bounds_eq hleft hright).bottomEndEquiv
        (left.links.linkEnds link)
    rw [ComponentRestrictionConstruction.linkEnds_naming,
      disjointUnionLeftRestrictionLinkEquiv_linkEnds, Sym2.map_map]
    apply congrArg (fun f => Sym2.map f (left.links.linkEnds link))
    funext endEdge
    exact (disjointUnionLeftRestrictionIncidenceIso_bottomEndEquiv
      left right bounds_eq hleft hright endEdge).symm

/-- Restricting the disjoint union to its right component image recovers the
right molecule data up to an exact structure isomorphism. -/
def disjointUnionRightCanonicalRestrictionDataIso
    (left right : MoleculeData)
    (bounds_eq : left.layers.bounds = right.layers.bounds)
    (hleft : left.WellFormed) (hright : right.WellFormed) :
    MoleculeDataIso right
      (componentRestrictionData
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)) where
  incidenceIso := disjointUnionRightRestrictionIncidenceIso
    left right bounds_eq hleft hright
  bounds_eq := bounds_eq.symm
  atomLayer_map atom := by
    change ((componentRestrictionData
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq)).layers.atomLayer
        (componentRestrictionAtomNaming
          (disjointUnionData left right bounds_eq)
          (disjointUnionDataRightComponents left right bounds_eq)
          (disjointUnionRightRestrictionAtomEquiv left right bounds_eq
            hright.atomsHaveTwoBottomPorts atom))).1 =
      (right.layers.atomLayer atom).1
    rw [ComponentRestrictionConstruction.atomLayer_naming]
    change ((disjointUnionLayers left right bounds_eq).atomLayer
      (RawIncidence.inrAtom left.incidence right.incidence atom)).1 =
      (right.layers.atomLayer atom).1
    rw [disjointUnionLayers_atomLayer_inr]
    exact AtomLayer.val_cast bounds_eq.symm (right.layers.atomLayer atom)
  startLayer_map line := by
    change ((componentRestrictionData
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq)).layers.startLayer
        (componentRestrictionLineNaming
          (disjointUnionData left right bounds_eq)
          (disjointUnionData_wellFormed left right bounds_eq hleft hright)
          (disjointUnionDataRightComponents left right bounds_eq)
          (disjointUnionRightRestrictionLineEquiv left right bounds_eq
            hleft.lineEndWellFormed hright.lineEndWellFormed line))).1 =
      (right.layers.startLayer line).1
    rw [ComponentRestrictionConstruction.startLayer_naming]
    change ((disjointUnionLayers left right bounds_eq).startLayer
      (RawIncidence.inrLine left.incidence right.incidence line)).1 =
      (right.layers.startLayer line).1
    rw [disjointUnionLayers_startLayer_inr]
    exact AtomLayer.val_cast bounds_eq.symm (right.layers.startLayer line)
  finishLayer_map line := by
    change FinishLayer.exactCode
      ((componentRestrictionData
        (disjointUnionData left right bounds_eq)
        (disjointUnionData_wellFormed left right bounds_eq hleft hright)
        (disjointUnionDataRightComponents left right bounds_eq)).layers.finishLayer
          (componentRestrictionLineNaming
            (disjointUnionData left right bounds_eq)
            (disjointUnionData_wellFormed left right bounds_eq hleft hright)
            (disjointUnionDataRightComponents left right bounds_eq)
            (disjointUnionRightRestrictionLineEquiv left right bounds_eq
              hleft.lineEndWellFormed hright.lineEndWellFormed line))) =
      FinishLayer.exactCode (right.layers.finishLayer line)
    rw [ComponentRestrictionConstruction.finishLayer_naming]
    change FinishLayer.exactCode
      ((disjointUnionLayers left right bounds_eq).finishLayer
        (RawIncidence.inrLine left.incidence right.incidence line)) =
      FinishLayer.exactCode (right.layers.finishLayer line)
    rw [disjointUnionLayers_finishLayer_inr]
    exact FinishLayer.exactCode_cast bounds_eq.symm
      (right.layers.finishLayer line)
  linkEnds_map link := by
    change (componentRestrictionData
      (disjointUnionData left right bounds_eq)
      (disjointUnionData_wellFormed left right bounds_eq hleft hright)
      (disjointUnionDataRightComponents left right bounds_eq)).links.linkEnds
        (componentRestrictionLinkNaming
          (disjointUnionData left right bounds_eq)
          (disjointUnionDataRightComponents left right bounds_eq)
          (disjointUnionRightRestrictionLinkEquiv
            left right bounds_eq link)) =
      Sym2.map
        (disjointUnionRightRestrictionIncidenceIso
          left right bounds_eq hleft hright).bottomEndEquiv
        (right.links.linkEnds link)
    rw [ComponentRestrictionConstruction.linkEnds_naming,
      disjointUnionRightRestrictionLinkEquiv_linkEnds, Sym2.map_map]
    apply congrArg (fun f => Sym2.map f (right.links.linkEnds link))
    funext endEdge
    exact (disjointUnionRightRestrictionIncidenceIso_bottomEndEquiv
      left right bounds_eq hleft hright endEdge).symm

end

end MoleculeData

end Boltzmann.Molecule
