module

public import Boltzmann.Molecule.LayerCutExactLines

/-!
# Complete component and cluster quotients of the actual temporal cut

The exact occurring-line equivalence reflects and preserves adjacency
through all retained atoms and through retained C-atoms separately.  The
generated equivalence relations therefore identify the complete component
and deleted-cluster carriers, including atom-free lines.  Both line-owner
maps and the cluster-to-component owner map commute literally with these
equivalences.  No representative qualification or graph hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

private theorem layerCutEqvGen_map
    {source target : Type*}
    {sourceRelation : source → source → Prop}
    {targetRelation : target → target → Prop}
    (map : source → target)
    (preserves : ∀ first second,
      sourceRelation first second → targetRelation (map first) (map second))
    {first second : source}
    (connected : Relation.EqvGen sourceRelation first second) :
    Relation.EqvGen targetRelation (map first) (map second) := by
  induction connected with
  | rel first second adjacent =>
      exact Relation.EqvGen.rel _ _ (preserves first second adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

private theorem layerCutEqvGen_equiv_iff
    {source target : Type*}
    {sourceRelation : source → source → Prop}
    {targetRelation : target → target → Prop}
    (bridge : source ≃ target)
    (preserves : ∀ first second,
      targetRelation (bridge first) (bridge second) ↔ sourceRelation first second)
    (first second : source) :
    Relation.EqvGen targetRelation (bridge first) (bridge second) ↔
      Relation.EqvGen sourceRelation first second := by
  constructor
  · intro connected
    have reflects : ∀ left right,
        targetRelation left right →
          sourceRelation (bridge.symm left) (bridge.symm right) := by
      intro left right adjacent
      apply (preserves (bridge.symm left) (bridge.symm right)).mp
      simpa only [bridge.apply_symm_apply] using adjacent
    have result := layerCutEqvGen_map bridge.symm reflects connected
    simpa only [bridge.symm_apply_apply] using result
  · exact layerCutEqvGen_map bridge
      (fun left right => (preserves left right).mpr)

/-- Complete layer-component connectivity is exactly preserved by the
actual cut-line equivalence, including its reflexive empty-line cases. -/
theorem layerCutExactSameLayerComponent_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).ExactSameLayerComponent
        (data.layerCutSoleLayer layer)
        (data.layerCutExactLineEquiv h layer first)
        (data.layerCutExactLineEquiv h layer second) ↔
      data.ExactSameLayerComponent layer first second :=
  layerCutEqvGen_equiv_iff
    (data.layerCutExactLineEquiv h layer)
    (data.layerCutExactLayerAdjacent_iff h layer) first second

/-- Connectivity after deleting O-atoms is exactly preserved on the
complete occurring-line carrier, not merely on lines meeting C-atoms. -/
theorem layerCutExactSameLayerCluster_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer) :
    (data.layerCutMoleculeData h layer).ExactSameLayerCluster
        (data.layerCutSoleLayer layer)
        (data.layerCutExactLineEquiv h layer first)
        (data.layerCutExactLineEquiv h layer second) ↔
      data.ExactSameLayerCluster layer first second :=
  layerCutEqvGen_equiv_iff
    (data.layerCutExactLineEquiv h layer)
    (data.layerCutExactLayerCAdjacent_iff h layer) first second

/-- The full component quotient of the original selected layer is
equivalent to the full component quotient of its actual temporal cut. -/
def layerCutExactComponentEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.ExactLayerComponent layer ≃
      (data.layerCutMoleculeData h layer).ExactLayerComponent
        (data.layerCutSoleLayer layer) :=
  Quotient.congr (data.layerCutExactLineEquiv h layer)
    fun first second =>
      (data.layerCutExactSameLayerComponent_iff h layer first second).symm

/-- The full deleted-cluster quotient of the original selected layer is
equivalent to that of its actual temporal cut. -/
def layerCutExactClusterEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.ExactLayerCluster layer ≃
      (data.layerCutMoleculeData h layer).ExactLayerCluster
        (data.layerCutSoleLayer layer) :=
  Quotient.congr (data.layerCutExactLineEquiv h layer)
    fun first second =>
      (data.layerCutExactSameLayerCluster_iff h layer first second).symm

/-- The component equivalence retains the owner of every actual line. -/
@[simp] theorem layerCutExactComponentEquiv_componentOfLine
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (line : data.ExactLayerLine layer) :
    data.layerCutExactComponentEquiv h layer
        (data.exactLayerComponentOfLine layer line) =
      (data.layerCutMoleculeData h layer).exactLayerComponentOfLine
        (data.layerCutSoleLayer layer)
        (data.layerCutExactLineEquiv h layer line) := rfl

/-- The deleted-cluster equivalence retains the owner of every actual line. -/
@[simp] theorem layerCutExactClusterEquiv_clusterOfLine
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (line : data.ExactLayerLine layer) :
    data.layerCutExactClusterEquiv h layer
        (data.exactLayerClusterOfLine layer line) =
      (data.layerCutMoleculeData h layer).exactLayerClusterOfLine
        (data.layerCutSoleLayer layer)
        (data.layerCutExactLineEquiv h layer line) := rfl

/-- The complete component owner of each deleted cluster commutes with
the actual cut equivalences on both quotient carriers. -/
theorem layerCutExactComponentEquiv_clusterOwner
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (cluster : data.ExactLayerCluster layer) :
    data.layerCutExactComponentEquiv h layer
        (data.exactLayerClusterToComponent layer cluster) =
      (data.layerCutMoleculeData h layer).exactLayerClusterToComponent
        (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster) := by
  refine Quotient.inductionOn cluster ?_
  intro line
  rfl

end

end Boltzmann.Molecule.MoleculeData
