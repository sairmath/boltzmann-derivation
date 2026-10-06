module

public import Boltzmann.Molecule.ActualPrefixClusterRank
public import Boltzmann.Molecule.ActualOffLayerClusterRank

/-!
# Original exact-cluster ranks and caps through any actual deletion prefix

Definition 12.8 and Proposition 12.9, printed pages 137--139 of the locked
arXiv:2408.07818v3. A later physical-layer refinement block must receive
the original per-cluster rank cap, not a newly assumed intermediate cap.
The existing in-layer one-step rank theorem and the actual off-layer
cluster-fiber theorem cover every deletion. Induct along the SAME existing
prefix and its exact occurring-line/cluster equivalences, retaining all
physical-layer casts and every C-empty or atom-free-line cluster.

No IsExactLayerRefining, target cap, forest, fullness, successful completed
block or whole-layer rank premise is added. Complete component caps and
the final finite-layer thin-index assembly remain separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

private theorem c2651_step_rank {source target : MoleculeData}
    (deletion : ODeletion source target) (layer : AtomLayer source.layers.bounds)
    (cluster : source.ExactLayerCluster layer) :
    target.exactLayerClusterRecollisionNumber deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) (deletion.exactLayerClusterEquiv layer cluster) =
      source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer cluster := by
  classical
  by_cases inLayer : source.layers.atomLayer deletion.site.atom = layer
  · exact deletion.exactLayerClusterRecollisionNumber_map layer inLayer cluster
  · exact deletion.exactLayerClusterRecollisionNumber_map_of_site_ne layer inLayer cluster

private def c2651_lineCast {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second) :
    data.ExactLayerLine first ≃ data.ExactLayerLine second := by
  cases same
  exact Equiv.refl _

private theorem c2651_lineCast_val {data : MoleculeData}
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    (c2651_lineCast same line).val = line.val := by
  cases same
  rfl

private theorem c2651_step_layer {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) :
    AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
      AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
  apply Subtype.ext
  simp only [AtomLayer.val_cast]

private theorem c2651_step_line {source middle target : MoleculeData}
    (first : ODeletion source middle) (rest : ODeletionPrefix middle target)
    (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer) :
    c2651_lineCast (c2651_step_layer first rest layer)
        (rest.exactLayerLineEquiv (AtomLayer.cast first.bounds_eq layer)
          (first.exactLayerLineEquiv layer line)) =
      (ODeletionPrefix.step first rest).exactLayerLineEquiv layer line := by
  apply Subtype.ext
  rw [c2651_lineCast_val, exactLayerLineEquiv_val,
    ODeletion.exactLayerLineEquiv_val, exactLayerLineEquiv_val]
  rfl

private theorem c2651_rank_cast_owner (data : MoleculeData) (wf : data.WellFormed)
    {first second : AtomLayer data.layers.bounds} (same : first = second)
    (line : data.ExactLayerLine first) :
    data.exactLayerClusterRecollisionNumber wf second
        (data.exactLayerClusterOfLine second (c2651_lineCast same line)) =
      data.exactLayerClusterRecollisionNumber wf first
        (data.exactLayerClusterOfLine first line) := by
  cases same
  rfl

/-- Every actual deletion prefix preserves each original exact cluster's
own integer rank on the SAME existing cluster equivalence, without any
per-step layer-refining condition. This includes empty and C-empty fibers. -/
theorem exactLayerClusterRecollisionNumber_map_any
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds) (cluster : source.ExactLayerCluster layer),
      target.exactLayerClusterRecollisionNumber trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq layer) (trace.exactLayerClusterEquiv layer cluster) =
        source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster := by
  induction trace with
  | done _ _ =>
      intro layer cluster
      rfl
  | @step source middle target first rest ih =>
      intro layer cluster
      refine Quotient.inductionOn cluster ?_
      intro line
      change target.exactLayerClusterRecollisionNumber (ODeletionPrefix.step first rest).target_wellFormed
          (AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer)
          ((ODeletionPrefix.step first rest).exactLayerClusterEquiv layer
            (source.exactLayerClusterOfLine layer line)) =
        source.exactLayerClusterRecollisionNumber (ODeletionPrefix.step first rest).source_wellFormed
          layer (source.exactLayerClusterOfLine layer line)
      rw [(ODeletionPrefix.step first rest).exactLayerClusterEquiv_clusterOfLine,
        ← c2651_step_line first rest layer line, c2651_rank_cast_owner,
        ← rest.exactLayerClusterEquiv_clusterOfLine,
        ih (AtomLayer.cast first.bounds_eq layer),
        ← first.exactLayerClusterEquiv_clusterOfLine]
      exact c2651_step_rank first layer (source.exactLayerClusterOfLine layer line)

/-- Transfer the ORIGINAL all-cluster cap to every target cluster of the
same queried physical layer, through the supplied arbitrary actual prefix.
No new intermediate/target cap or nonnegativity premise is requested. -/
theorem exactLayerClusterRecollisionNumber_le_of_originalCap
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) (Gamma : ℤ)
    (originalCap : ∀ cluster : source.ExactLayerCluster layer,
      source.exactLayerClusterRecollisionNumber trace.source_wellFormed layer cluster ≤ Gamma) :
    ∀ cluster : target.ExactLayerCluster (AtomLayer.cast trace.bounds_eq layer),
      target.exactLayerClusterRecollisionNumber trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) cluster ≤ Gamma := by
  intro cluster
  obtain ⟨original, rfl⟩ := (trace.exactLayerClusterEquiv layer).surjective cluster
  rw [trace.exactLayerClusterRecollisionNumber_map_any layer original]
  exact originalCap original

end

end Boltzmann.Molecule.ODeletionPrefix
