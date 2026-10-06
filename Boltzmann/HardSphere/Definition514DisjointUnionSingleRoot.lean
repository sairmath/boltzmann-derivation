module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.Molecule.DisjointUnionComponents

/-!
# Literal single-root predicates under binary disjoint union

Source: locked `2408.07818v3`, Definition 5.14 and Proposition 5.16,
printed pp. 49–54, especially the single-component classification preceding
(5.58), p. 52, and inverse component assembly (5.61).

The public statements preserve and reflect the exact predicate underlying
`Definition514SingleRoot`.  The previous labels are the literal union of
the two original sets.  Only the opposite set must consist of labels of
its own summand; otherwise an absent label could mark the other summand.
No exact-F certificate, target classification, nonempty line carrier, or
component-order alignment is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

private theorem single_root_iff_unique_and_unmarked
    (M : LabeledMolecule) (previous : Finset ℕ)
    (root : M.data.incidence.Line) :
    (M.data.layers.IsRootLine root ∧
      definition57ExactComponentOfLine M root ∉
        definition514CanonicalResidualComponents M previous) ↔
    M.data.layers.IsRootLine root ∧
      (∀ line, definition57ExactComponentOfLine M line =
          definition57ExactComponentOfLine M root → M.labels line ∉ previous) ∧
      (∀ other, M.data.layers.IsRootLine other →
        definition57ExactComponentOfLine M other =
          definition57ExactComponentOfLine M root → other = root) := by
  let component := definition57ExactComponentOfLine M root
  let roots := M.data.layers.rootLines.filter fun line =>
    definition57ExactComponentOfLine M line = component
  have membership : component ∈ definition514CanonicalResidualComponents M previous ↔
      (∃ line ∈ M.labels.linesLabeledBy previous,
        definition57ExactComponentOfLine M line = component) ∨ 2 ≤ roots.card := by
    simp only [definition514CanonicalResidualComponents, Finset.mem_filter]
    exact and_iff_right (Finset.mem_image.mpr
      ⟨root, M.data.incidence.mem_lineFinset root, rfl⟩)
  constructor
  · rintro ⟨isRoot, notSelected⟩
    have rootMem : root ∈ roots := Finset.mem_filter.mpr
      ⟨(M.data.layers.mem_rootLines root).mpr isRoot, rfl⟩
    have atMostOne : roots.card ≤ 1 := by
      have notTwo : ¬ 2 ≤ roots.card := fun h =>
        notSelected (membership.mpr (Or.inr h))
      omega
    refine ⟨isRoot, ?_, ?_⟩
    · intro line owner marked
      exact notSelected (membership.mpr (Or.inl
        ⟨line, (M.labels.mem_linesLabeledBy previous line).mpr marked, owner⟩))
    · intro other otherRoot owner
      exact Finset.card_le_one_iff.mp atMostOne
        (Finset.mem_filter.mpr
          ⟨(M.data.layers.mem_rootLines other).mpr otherRoot, owner⟩) rootMem
  · rintro ⟨isRoot, unmarked, unique⟩
    refine ⟨isRoot, ?_⟩
    intro selected
    rcases membership.mp selected with hit | two
    · obtain ⟨line, marked, owner⟩ := hit
      exact unmarked line owner
        ((M.labels.mem_linesLabeledBy previous line).mp marked)
    · obtain ⟨first, firstMem, second, secondMem, distinct⟩ :=
        Finset.one_lt_card.mp two
      have firstEq := unique first
        ((M.data.layers.mem_rootLines first).mp (Finset.mem_filter.mp firstMem).1)
        (Finset.mem_filter.mp firstMem).2
      have secondEq := unique second
        ((M.data.layers.mem_rootLines second).mp (Finset.mem_filter.mp secondMem).1)
        (Finset.mem_filter.mp secondMem).2
      exact distinct (firstEq.trans secondEq.symm)

/-- An embedding that exactly covers the selected complete-component fiber,
preserves and reflects its owner and root predicates, and transports the
literal marking, preserves and reflects the original single-root predicate.
The binary union applications below construct all these data explicitly. -/
theorem definition514SingleRootPredicate_iff_of_componentFiberEmbedding
    (source target : LabeledMolecule) (sourcePrevious targetPrevious : Finset ℕ)
    (embedding : source.data.incidence.Line ↪ target.data.incidence.Line)
    (root : source.data.incidence.Line)
    (rootMap : ∀ line, target.data.layers.IsRootLine (embedding line) ↔
      source.data.layers.IsRootLine line)
    (ownerMap : ∀ line,
      definition57ExactComponentOfLine target (embedding line) =
          definition57ExactComponentOfLine target (embedding root) ↔
        definition57ExactComponentOfLine source line =
          definition57ExactComponentOfLine source root)
    (fiber : ∀ line,
      definition57ExactComponentOfLine target line =
          definition57ExactComponentOfLine target (embedding root) →
        ∃ original, embedding original = line)
    (markedMap : ∀ line, target.labels (embedding line) ∈ targetPrevious ↔
      source.labels line ∈ sourcePrevious) :
    (target.data.layers.IsRootLine (embedding root) ∧
      definition57ExactComponentOfLine target (embedding root) ∉
        definition514CanonicalResidualComponents target targetPrevious) ↔
    (source.data.layers.IsRootLine root ∧
      definition57ExactComponentOfLine source root ∉
        definition514CanonicalResidualComponents source sourcePrevious) := by
  rw [single_root_iff_unique_and_unmarked, single_root_iff_unique_and_unmarked]
  constructor
  · rintro ⟨isRoot, unmarked, unique⟩
    refine ⟨(rootMap root).mp isRoot, ?_, ?_⟩
    · intro line owner marked
      exact unmarked (embedding line) ((ownerMap line).mpr owner)
        ((markedMap line).mpr marked)
    · intro other otherRoot owner
      exact embedding.injective
        (unique (embedding other) ((rootMap other).mpr otherRoot)
          ((ownerMap other).mpr owner))
  · rintro ⟨isRoot, unmarked, unique⟩
    refine ⟨(rootMap root).mpr isRoot, ?_, ?_⟩
    · intro line owner marked
      obtain ⟨original, rfl⟩ := fiber line owner
      exact unmarked original ((ownerMap original).mp owner)
        ((markedMap original).mp marked)
    · intro other otherRoot owner
      obtain ⟨original, rfl⟩ := fiber other owner
      exact congrArg embedding
        (unique original ((rootMap original).mp otherRoot)
          ((ownerMap original).mp owner))

/-- The literal single-root predicate is preserved and reflected on the
left summand.  Labels in the opposite previous set cannot mark a left line. -/
theorem definition514LabeledDisjointUnion_singleRoot_inl_iff
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (Hleft Hright : Finset ℕ) (hOtherSubset : Hright ⊆ right.labels.labelSet)
    (root : left.data.incidence.Line) :
    let union := LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
    let injected := RawIncidence.inlLine left.data.incidence right.data.incidence root
    (union.data.layers.IsRootLine injected ∧
      definition57ExactComponentOfLine union injected ∉
        definition514CanonicalResidualComponents union (Hleft ∪ Hright)) ↔
    (left.data.layers.IsRootLine root ∧
      definition57ExactComponentOfLine left root ∉
        definition514CanonicalResidualComponents left Hleft) := by
  let union := LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
  let components := RawIncidence.disjointUnionComponentEquiv
    left.data.incidence right.data.incidence
  have ownerLeft (line : left.data.incidence.Line) :
      definition57ExactComponentOfLine union
          (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
        components (.inl (definition57ExactComponentOfLine left line)) :=
    (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
      left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
      right.wellFormed.lineEndWellFormed line).symm
  have ownerRight (line : right.data.incidence.Line) :
      definition57ExactComponentOfLine union
          (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
        components (.inr (definition57ExactComponentOfLine right line)) :=
    (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
      left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
      right.wellFormed.lineEndWellFormed line).symm
  refine definition514SingleRootPredicate_iff_of_componentFiberEmbedding
    left union Hleft (Hleft ∪ Hright)
    (RawIncidence.inlLine left.data.incidence right.data.incidence) root ?_ ?_ ?_ ?_
  · intro line
    change (MoleculeData.disjointUnionLayers left.data right.data boundsEq).IsRootLine
      (RawIncidence.inlLine left.data.incidence right.data.incidence line) ↔ _
    unfold LayerData.IsRootLine
    rw [MoleculeData.disjointUnionLayers_finishLayer_inl]
    rfl
  · intro line
    constructor
    · intro equal
      exact Sum.inl.inj (components.injective
        ((ownerLeft line).symm.trans (equal.trans (ownerLeft root))))
    · intro equal
      exact (ownerLeft line).trans
        ((congrArg components (congrArg Sum.inl equal)).trans (ownerLeft root).symm)
  · intro line owner
    obtain ⟨original, rfl⟩ := (RawIncidence.disjointUnionLineEquiv
      left.data.incidence right.data.incidence).surjective line
    cases original with
    | inl original => exact ⟨original, rfl⟩
    | inr original =>
        change definition57ExactComponentOfLine union
          (RawIncidence.inrLine left.data.incidence right.data.incidence original) = _
          at owner
        have different := components.injective
          ((ownerRight original).symm.trans (owner.trans (ownerLeft root)))
        cases different
  · intro line
    change union.labels
      (RawIncidence.inlLine left.data.incidence right.data.incidence line) ∈
        Hleft ∪ Hright ↔ left.labels line ∈ Hleft
    rw [LabeledMolecule.disjointUnion_label_inl, Finset.mem_union]
    constructor
    · rintro (marked | opposite)
      · exact marked
      · exact False.elim (Finset.disjoint_left.mp labelDisjoint
          ((left.labels.mem_labelSet _).mpr ⟨line, rfl⟩) (hOtherSubset opposite))
    · exact Or.inl

/-- The literal single-root predicate is preserved and reflected on the
right summand, including the exact cast of its root sentinel. -/
theorem definition514LabeledDisjointUnion_singleRoot_inr_iff
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (Hleft Hright : Finset ℕ) (hOtherSubset : Hleft ⊆ left.labels.labelSet)
    (root : right.data.incidence.Line) :
    let union := LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
    let injected := RawIncidence.inrLine left.data.incidence right.data.incidence root
    (union.data.layers.IsRootLine injected ∧
      definition57ExactComponentOfLine union injected ∉
        definition514CanonicalResidualComponents union (Hleft ∪ Hright)) ↔
    (right.data.layers.IsRootLine root ∧
      definition57ExactComponentOfLine right root ∉
        definition514CanonicalResidualComponents right Hright) := by
  let union := LabeledMolecule.disjointUnion left right boundsEq labelDisjoint
  let components := RawIncidence.disjointUnionComponentEquiv
    left.data.incidence right.data.incidence
  have ownerLeft (line : left.data.incidence.Line) :
      definition57ExactComponentOfLine union
          (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
        components (.inl (definition57ExactComponentOfLine left line)) :=
    (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
      left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
      right.wellFormed.lineEndWellFormed line).symm
  have ownerRight (line : right.data.incidence.Line) :
      definition57ExactComponentOfLine union
          (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
        components (.inr (definition57ExactComponentOfLine right line)) :=
    (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
      left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
      right.wellFormed.lineEndWellFormed line).symm
  refine definition514SingleRootPredicate_iff_of_componentFiberEmbedding
    right union Hright (Hleft ∪ Hright)
    (RawIncidence.inrLine left.data.incidence right.data.incidence) root ?_ ?_ ?_ ?_
  · intro line
    change (MoleculeData.disjointUnionLayers left.data right.data boundsEq).IsRootLine
      (RawIncidence.inrLine left.data.incidence right.data.incidence line) ↔ _
    unfold LayerData.IsRootLine
    rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
    exact FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _
  · intro line
    constructor
    · intro equal
      exact Sum.inr.inj (components.injective
        ((ownerRight line).symm.trans (equal.trans (ownerRight root))))
    · intro equal
      exact (ownerRight line).trans
        ((congrArg components (congrArg Sum.inr equal)).trans (ownerRight root).symm)
  · intro line owner
    obtain ⟨original, rfl⟩ := (RawIncidence.disjointUnionLineEquiv
      left.data.incidence right.data.incidence).surjective line
    cases original with
    | inl original =>
        change definition57ExactComponentOfLine union
          (RawIncidence.inlLine left.data.incidence right.data.incidence original) = _
          at owner
        have different := components.injective
          ((ownerLeft original).symm.trans (owner.trans (ownerRight root)))
        cases different
    | inr original => exact ⟨original, rfl⟩
  · intro line
    change union.labels
      (RawIncidence.inrLine left.data.incidence right.data.incidence line) ∈
        Hleft ∪ Hright ↔ right.labels line ∈ Hright
    rw [LabeledMolecule.disjointUnion_label_inr, Finset.mem_union]
    constructor
    · rintro (opposite | marked)
      · exact False.elim (Finset.disjoint_left.mp labelDisjoint
          (hOtherSubset opposite) ((right.labels.mem_labelSet _).mpr ⟨line, rfl⟩))
      · exact marked
    · exact Or.inr

end

end Boltzmann.HardSphere
