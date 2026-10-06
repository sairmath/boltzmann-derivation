module

public import Boltzmann.Molecule.ActualLayerRefinementPrefix
public import Boltzmann.Molecule.ActualODeletionPrefixReaders
public import Boltzmann.Molecule.ActualPartialDeletionLiteralInput
public import Boltzmann.Molecule.ODeletionExactLayerClusterRank

/-!
# Original exact-cluster ranks through an actual refining prefix

Compose the actual one-step occurring-line and cluster equivalences in
the surgery order, on the same physical layer and all its empty lines.
The literal selected-site condition in IsExactLayerRefining supplies each
one-step rank theorem. Thus each terminal cluster keeps its own original
integer recollision number, not just an aggregate rank sum.

The existing constructed terminating prefix is then consumed with original
positive-rank cluster owners. There is no supplied rank law, terminal law,
successful trace, component correspondence or all-C target. Complete
components may split. Deletion-count bounds, unaffected-component laws,
component-rank assembly and thin layers are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletionPrefix

private def c2609_lineCast {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second) :
    data.ExactLayerLine first ≃ data.ExactLayerLine second := by
  cases same
  exact Equiv.refl _

private def c2609_clusterCast {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second) :
    data.ExactLayerCluster first ≃ data.ExactLayerCluster second := by
  cases same
  exact Equiv.refl _

private theorem c2609_lineCast_val {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    (c2609_lineCast same line).val = line.val := by
  cases same
  rfl

private theorem c2609_clusterCast_clusterOfLine {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    c2609_clusterCast same (data.exactLayerClusterOfLine first line) =
      data.exactLayerClusterOfLine second (c2609_lineCast same line) := by
  cases same
  rfl

private theorem c2609_clusterCast_rank {data : MoleculeData}
    (wf : data.WellFormed)
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (cluster : data.ExactLayerCluster first) :
    data.exactLayerClusterRecollisionNumber wf second (c2609_clusterCast same cluster) =
      data.exactLayerClusterRecollisionNumber wf first cluster := by
  cases same
  rfl

private theorem c2609_step_layer {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

/-- Compose the same actual occurring-line maps, retaining every original
physical-layer line, including empty lines. Refinement is not needed. -/
def exactLayerLineEquiv :
    {source target : MoleculeData} → (trace : ODeletionPrefix source target) →
      (layer : AtomLayer source.layers.bounds) →
      source.ExactLayerLine layer ≃
        target.ExactLayerLine (AtomLayer.cast trace.bounds_eq layer)
  | _, _, .done _ _, _ => Equiv.refl _
  | _, _, .step first rest, layer =>
      (first.exactLayerLineEquiv layer).trans
        ((exactLayerLineEquiv rest (AtomLayer.cast first.bounds_eq layer)).trans
          (c2609_lineCast (c2609_step_layer first rest layer)))

/-- Compose the exact line-based cluster quotients through the actual
surgeries, without discarding zero-C or isolated empty-line clusters. -/
def exactLayerClusterEquiv :
    {source target : MoleculeData} → (trace : ODeletionPrefix source target) →
      (layer : AtomLayer source.layers.bounds) →
      source.ExactLayerCluster layer ≃
        target.ExactLayerCluster (AtomLayer.cast trace.bounds_eq layer)
  | _, _, .done _ _, _ => Equiv.refl _
  | _, _, .step first rest, layer =>
      (first.exactLayerClusterEquiv layer).trans
        ((exactLayerClusterEquiv rest (AtomLayer.cast first.bounds_eq layer)).trans
          (c2609_clusterCast (c2609_step_layer first rest layer)))

/-- The restricted composite has the literal particle-line value already
defined for the supplied actual prefix; no new line map is chosen. -/
@[simp] theorem exactLayerLineEquiv_val {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer),
      (trace.exactLayerLineEquiv layer line).val = trace.lineEquiv line.val := by
  induction trace with
  | done _ _ =>
      intro layer line
      rfl
  | step first rest ih =>
      intro layer line
      change (c2609_lineCast (c2609_step_layer first rest layer)
        (rest.exactLayerLineEquiv (AtomLayer.cast first.bounds_eq layer)
          (first.exactLayerLineEquiv layer line))).val =
        rest.lineEquiv (first.lineEquiv line.val)
      rw [c2609_lineCast_val, ih, ODeletion.exactLayerLineEquiv_val]

/-- Every original line's cluster owner is the owner of its SAME mapped
line after the actual prefix, with all dependent layer casts retained. -/
@[simp] theorem exactLayerClusterEquiv_clusterOfLine
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer),
      trace.exactLayerClusterEquiv layer (source.exactLayerClusterOfLine layer line) =
        target.exactLayerClusterOfLine (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer line) := by
  induction trace with
  | done _ _ =>
      intro layer line
      rfl
  | @step source middle target first rest ih =>
      intro layer line
      change c2609_clusterCast (c2609_step_layer first rest layer)
        (rest.exactLayerClusterEquiv (AtomLayer.cast first.bounds_eq layer)
          (first.exactLayerClusterEquiv layer (source.exactLayerClusterOfLine layer line))) =
        target.exactLayerClusterOfLine
          (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer)
          (c2609_lineCast (c2609_step_layer first rest layer)
            (rest.exactLayerLineEquiv (AtomLayer.cast first.bounds_eq layer)
              (first.exactLayerLineEquiv layer line)))
      rw [ODeletion.exactLayerClusterEquiv_clusterOfLine, ih,
        c2609_clusterCast_clusterOfLine]

/-- An actual exact-layer refining prefix preserves each original
cluster's own rank. Its literal per-step site-in-layer condition supplies
the proved one-deletion rank law; no correspondence is a new premise. -/
theorem exactLayerClusterRecollisionNumber_map
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds)
      (_refines : trace.IsExactLayerRefining layer)
      (cluster : source.ExactLayerCluster layer),
      target.exactLayerClusterRecollisionNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerClusterEquiv layer cluster) =
        source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster := by
  induction trace with
  | done _ _ =>
      intro layer _ cluster
      rfl
  | @step source middle target first rest ih =>
      intro layer refines cluster
      change target.exactLayerClusterRecollisionNumber rest.target_wellFormed
        (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer)
        (c2609_clusterCast (c2609_step_layer first rest layer)
          (rest.exactLayerClusterEquiv (AtomLayer.cast first.bounds_eq layer)
            (first.exactLayerClusterEquiv layer cluster))) =
        source.exactLayerClusterRecollisionNumber first.sourceWellFormed layer cluster
      rw [c2609_clusterCast_rank,
        ih (AtomLayer.cast first.bounds_eq layer) refines.2.2]
      exact first.exactLayerClusterRecollisionNumber_map layer refines.1 cluster

end ODeletionPrefix

namespace MoleculeData

/-- The actual Definition 12.8 prefix separates distinct ORIGINAL cyclic
clusters: two original positive-rank owners whose actual terminal lines
are in one complete component must be the same original cluster. The
prefix, target, forest and terminal law are all constructed internally. -/
theorem exists_actualExactLayerRefiningPrefix_originalRanks
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (forest : data.ExactLayerClusterGraphIsForest wf layer) :
    ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
      trace.IsExactLayerRefining layer ∧ target.IsFull ∧
      target.ExactLayerClusterGraphIsForest trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) ∧
      ∀ p q : data.ExactLayerLine layer,
        0 < data.exactLayerClusterRecollisionNumber wf layer
          (data.exactLayerClusterOfLine layer p) →
        0 < data.exactLayerClusterRecollisionNumber wf layer
          (data.exactLayerClusterOfLine layer q) →
        target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer p)
          (trace.exactLayerLineEquiv layer q) →
        data.exactLayerClusterOfLine layer p =
          data.exactLayerClusterOfLine layer q := by
  obtain ⟨target, trace, bounds, refines, targetFull, targetForest, terminal⟩ :=
    data.exists_actualExactLayerRefiningPrefix wf full layer forest
  refine ⟨target, trace, refines, targetFull, targetForest, ?_⟩
  intro p q pPositive qPositive connected
  have targetPositive (line : data.ExactLayerLine layer)
      (positive : 0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer line)) :
      0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer)
        (target.exactLayerClusterOfLine (AtomLayer.cast trace.bounds_eq layer)
          (trace.exactLayerLineEquiv layer line)) := by
    rw [← trace.exactLayerClusterEquiv_clusterOfLine layer line,
      trace.exactLayerClusterRecollisionNumber_map layer refines]
    exact positive
  apply (trace.exactLayerClusterEquiv layer).injective
  rw [trace.exactLayerClusterEquiv_clusterOfLine,
    trace.exactLayerClusterEquiv_clusterOfLine]
  exact terminal (trace.exactLayerLineEquiv layer p) (trace.exactLayerLineEquiv layer q)
    (targetPositive p pPositive) (targetPositive q qPositive) connected

end MoleculeData

end

end Boltzmann.Molecule
