module

public import Boltzmann.HardSphere.Section5OriginalCreationTraceConstruction
public import Boltzmann.HardSphere.Definition57DisjointUnionODeletion

/-!
# Adjoin an untouched complement to actual labeled creations

The complement step in (5.30) uses the existing one-step surgery lift.
Every original creation, physical label and original edge-pair identity
survives in the left summand. The right molecule is never modified.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule
noncomputable section

/-- Lift an actual labeled O-creation using the existing union surgery. -/
def _root_.Boltzmann.Molecule.LabeledOCreation.disjointUnionInl {source target : LabeledMolecule}
    (created : LabeledOCreation source target) (right : LabeledMolecule)
    (sourceBounds : source.data.layers.bounds = right.data.layers.bounds)
    (targetBounds : target.data.layers.bounds = right.data.layers.bounds)
    (sourceDisjoint : Disjoint source.labels.labelSet right.labels.labelSet)
    (targetDisjoint : Disjoint target.labels.labelSet right.labels.labelSet) :
    LabeledOCreation (LabeledMolecule.disjointUnion source right sourceBounds sourceDisjoint)
      (LabeledMolecule.disjointUnion target right targetBounds targetDisjoint) where
  creation := created.creation.disjointUnionInl right.data right.wellFormed targetBounds
  labels_eq := by
    apply LineLabeling.ext
    intro line
    change (LabeledMolecule.disjointUnion target right targetBounds targetDisjoint).labels line =
      (LabeledMolecule.disjointUnion source right sourceBounds sourceDisjoint).labels
        (created.creation.disjointUnionInlLineEquiv right.data line)
    refine RawIncidence.disjointUnion_line_cases target.data.incidence right.data.incidence
      (fun original =>
        (LabeledMolecule.disjointUnion target right targetBounds targetDisjoint).labels original =
          (LabeledMolecule.disjointUnion source right sourceBounds sourceDisjoint).labels
            (created.creation.disjointUnionInlLineEquiv right.data original)) ?_ ?_ line
    · intro original
      rw [ODeletion.disjointUnionInlLineEquiv_inl,
        LabeledMolecule.disjointUnion_label_inl, LabeledMolecule.disjointUnion_label_inl]
      exact created.label_map original
    · intro original
      rw [ODeletion.disjointUnionInlLineEquiv_inr,
        LabeledMolecule.disjointUnion_label_inr, LabeledMolecule.disjointUnion_label_inr]

namespace LabeledOCreationChain

/-- The same complete creation chain with an arbitrary disjoint unchanged
right molecule. Its target is the literal union, not an existential witness. -/
def disjointUnionInl {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (right : LabeledMolecule)
    (bounds : start.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint start.labels.labelSet right.labels.labelSet) :
    LabeledOCreationChain (LabeledMolecule.disjointUnion start right bounds disjoint)
      (LabeledMolecule.disjointUnion target right (chain.bounds_eq_start.trans bounds)
        (by rw [chain.labelSet_eq_start]; exact disjoint)) := by
  induction chain with
  | nil => exact .nil
  | @snoc current target prior created ih =>
      exact ih.snoc (created.disjointUnionInl right _ _ _ _)

/-- Original left-edge ancestry is unchanged under complement gluing. -/
theorem disjointUnionInl_edgeToStart_inl {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (right : LabeledMolecule)
    (bounds : start.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint start.labels.labelSet right.labels.labelSet)
    (edge : target.data.incidence.Edge) :
    (chain.disjointUnionInl right bounds disjoint).edgeToStart
        (RawIncidence.inlEdge target.data.incidence right.data.incidence edge) =
      RawIncidence.inlEdge start.data.incidence right.data.incidence (chain.edgeToStart edge) := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change (prior.disjointUnionInl right bounds disjoint).edgeToStart
        (created.creation.disjointUnionInlEdgeMap right.data
          (RawIncidence.inlEdge _ _ edge)) = _
      rw [ODeletion.disjointUnionInlEdgeMap_inl]
      exact ih (created.creation.edgeMap edge)

/-- Every right edge remains the very same complementary edge. -/
theorem disjointUnionInl_edgeToStart_inr {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (right : LabeledMolecule)
    (bounds : start.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint start.labels.labelSet right.labels.labelSet)
    (edge : right.data.incidence.Edge) :
    (chain.disjointUnionInl right bounds disjoint).edgeToStart
        (RawIncidence.inrEdge target.data.incidence right.data.incidence edge) =
      RawIncidence.inrEdge start.data.incidence right.data.incidence edge := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change (prior.disjointUnionInl right bounds disjoint).edgeToStart
        (created.creation.disjointUnionInlEdgeMap right.data
          (RawIncidence.inrEdge _ _ edge)) = _
      rw [ODeletion.disjointUnionInlEdgeMap_inr]
      exact ih

/-- The entire original pair list is the literal left injection, with no
extra pair, duplicate or chronology change. -/
theorem disjointUnionInl_originalEdgePairs {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) (right : LabeledMolecule)
    (bounds : start.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint start.labels.labelSet right.labels.labelSet) :
    (chain.disjointUnionInl right bounds disjoint).originalEdgePairs =
      chain.originalEdgePairs.map
        (Sym2.map (RawIncidence.inlEdge start.data.incidence right.data.incidence)) := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      change (prior.disjointUnionInl right bounds disjoint).originalEdgePairs ++
        [Sym2.mk
          ((prior.disjointUnionInl right bounds disjoint).edgeToStart
            (RawIncidence.inlEdge _ _ created.creation.firstReplacement))
          ((prior.disjointUnionInl right bounds disjoint).edgeToStart
            (RawIncidence.inlEdge _ _ created.creation.secondReplacement))] = _
      rw [ih, disjointUnionInl_edgeToStart_inl, disjointUnionInl_edgeToStart_inl]
      simp only [originalEdgePairs, List.map_append, List.map_cons, List.map_nil, Sym2.map_mk]
      rfl

end LabeledOCreationChain
end
end Boltzmann.HardSphere
