module

public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.HardSphere.ExactPenroseClusters

/-!
# Root witnesses in the native disjoint union

The existing edge-component equivalence identifies each complete component
with its original summand, including components consisting of an atom-free
line. Original line ownership and root status transport pointwise along the
native line injections. Consequently root witnesses in both inputs give root
witnesses in every exact component of the labeled union.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Molecule

noncomputable section

/-- The native left line retains exactly its original root status. -/
@[simp] theorem toy_disjointUnion_isRootLine_inl_iff
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : left.data.incidence.Line) :
    (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint).data.layers.IsRootLine
        (RawIncidence.inlLine left.data.incidence right.data.incidence line) ↔
      left.data.layers.IsRootLine line := by
  unfold LayerData.IsRootLine
  exact congrArg (fun finish => finish = FinishLayer.rootSentinel)
    (MoleculeData.disjointUnionLayers_finishLayer_inl left.data right.data boundsEq line) |>.to_iff

/-- The native right line retains exactly its original root status. -/
@[simp] theorem toy_disjointUnion_isRootLine_inr_iff
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : right.data.incidence.Line) :
    (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint).data.layers.IsRootLine
        (RawIncidence.inrLine left.data.incidence right.data.incidence line) ↔
      right.data.layers.IsRootLine line := by
  unfold LayerData.IsRootLine
  change (MoleculeData.disjointUnionLayers left.data right.data boundsEq).finishLayer _ = _ ↔ _
  rw [MoleculeData.disjointUnionLayers_finishLayer_inr]
  exact FinishLayer.cast_eq_rootSentinel_iff boundsEq.symm _

/-- Exact component ownership of a left line is the original component's image. -/
@[simp] theorem toy_disjointUnion_exactComponentOfLine_inl
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : left.data.incidence.Line) :
    definition57ExactComponentOfLine
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint)
        (RawIncidence.inlLine left.data.incidence right.data.incidence line) =
      RawIncidence.disjointUnionComponentEquiv left.data.incidence right.data.incidence
        (.inl (definition57ExactComponentOfLine left line)) := by
  exact (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inl
    left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
    right.wellFormed.lineEndWellFormed line).symm

/-- Exact component ownership of a right line is the original component's image. -/
@[simp] theorem toy_disjointUnion_exactComponentOfLine_inr
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (line : right.data.incidence.Line) :
    definition57ExactComponentOfLine
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint)
        (RawIncidence.inrLine left.data.incidence right.data.incidence line) =
      RawIncidence.disjointUnionComponentEquiv left.data.incidence right.data.incidence
        (.inr (definition57ExactComponentOfLine right line)) := by
  exact (RawIncidence.disjointUnionComponentEquiv_componentOfLine_inr
    left.data.incidence right.data.incidence left.wellFormed.lineEndWellFormed
    right.wellFormed.lineEndWellFormed line).symm

/-- Root witnesses in the two original molecules cover every complete exact
component of their native labeled disjoint union. -/
theorem toy_disjointUnion_exactComponentsContainRoots
    (left right : LabeledMolecule)
    (boundsEq : left.data.layers.bounds = right.data.layers.bounds)
    (labelDisjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (hleft : ∀ component : Definition57ExactComponent left,
      Definition57ExactComponentContainsRoot left component)
    (hright : ∀ component : Definition57ExactComponent right,
      Definition57ExactComponentContainsRoot right component) :
    ∀ component : Definition57ExactComponent
      (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint),
      Definition57ExactComponentContainsRoot
        (LabeledMolecule.disjointUnion left right boundsEq labelDisjoint) component := by
  intro component
  obtain ⟨source, rfl⟩ :=
    (RawIncidence.disjointUnionComponentEquiv left.data.incidence right.data.incidence).surjective
      component
  cases source with
  | inl component =>
    obtain ⟨line, hroot, howner⟩ := hleft component
    refine ⟨RawIncidence.inlLine left.data.incidence right.data.incidence line,
      (toy_disjointUnion_isRootLine_inl_iff left right boundsEq labelDisjoint line).2 hroot, ?_⟩
    rw [toy_disjointUnion_exactComponentOfLine_inl, howner]
  | inr component =>
    obtain ⟨line, hroot, howner⟩ := hright component
    refine ⟨RawIncidence.inrLine left.data.incidence right.data.incidence line,
      (toy_disjointUnion_isRootLine_inr_iff left right boundsEq labelDisjoint line).2 hroot, ?_⟩
    rw [toy_disjointUnion_exactComponentOfLine_inr, howner]

end

end Boltzmann.HardSphere
