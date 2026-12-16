module

public import Boltzmann.Estimates.Prop1213ActualPrefixCrossing

/-!
# Complete physical component reflection through the same actual prefix

Read every target adjacency through the literal retained atom and original
particle-line maps. Complete components may split but cannot join. The
induced collapse on exact complete components is surjective and retains
each original line owner. Empty-line reflexive components are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

private theorem retained_layer {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (layer : AtomLayer source.layers.bounds)
    (atom : target.incidence.Atom)
    (atLayer : target.layers.atomLayer atom = AtomLayer.cast trace.bounds_eq layer) :
    source.layers.atomLayer (trace.retainedAtomEmbedding atom) = layer := by
  obtain ⟨bounds, reader⟩ := trace.atomLayer_retainedAtomEmbedding
  have same := reader atom
  rw [atLayer] at same
  apply Subtype.ext
  have values := congrArg Subtype.val same
  simpa only [AtomLayer.val_cast] using values.symm

/-- Target connectivity of the SAME actual mapped occurring lines reflects
to original connectivity, including all original empty-line cases. -/
theorem q1213_actual_prefix_complete_component_reflect
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) (first second : source.ExactLayerLine layer)
    (connected : target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer)
      (trace.exactLayerLineEquiv layer first) (trace.exactLayerLineEquiv layer second)) :
    source.ExactSameLayerComponent layer first second := by
  let lines := trace.exactLayerLineEquiv layer
  have reflects {a b : target.ExactLayerLine (AtomLayer.cast trace.bounds_eq layer)}
      (path : target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer) a b) :
      source.ExactSameLayerComponent layer (lines.symm a) (lines.symm b) := by
    change Relation.EqvGen (target.ExactLayerAdjacent _) a b at path
    induction path with
    | rel a b adjacent =>
        obtain ⟨atom, atLayer, firstOn, secondOn⟩ := adjacent
        have firstMapped : target.incidence.AtomOnLine atom (trace.lineEquiv (lines.symm a).val) := by
          rw [← trace.exactLayerLineEquiv_val]
          simpa only [lines, Equiv.apply_symm_apply] using firstOn
        have secondMapped : target.incidence.AtomOnLine atom (trace.lineEquiv (lines.symm b).val) := by
          rw [← trace.exactLayerLineEquiv_val]
          simpa only [lines, Equiv.apply_symm_apply] using secondOn
        exact Relation.EqvGen.rel _ _ ⟨trace.retainedAtomEmbedding atom,
          retained_layer trace layer atom atLayer,
          (trace.atomOnLine_retainedAtomEmbedding_iff atom (lines.symm a).val).mp firstMapped,
          (trace.atomOnLine_retainedAtomEmbedding_iff atom (lines.symm b).val).mp secondMapped⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ firstIH secondIH => exact Relation.EqvGen.trans _ _ _ firstIH secondIH
  have original := reflects connected
  simpa only [lines, Equiv.symm_apply_apply] using original

/-- The actual prefix collapses each current complete component to its
original owner, on the existing line equivalence without selecting atoms. -/
noncomputable def q1213ActualComponentCollapse
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) :
    target.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer) → source.ExactLayerComponent layer :=
  Quotient.map (trace.exactLayerLineEquiv layer).symm fun first second connected => by
    change target.ExactSameLayerComponent (AtomLayer.cast trace.bounds_eq layer) first second at connected
    apply q1213_actual_prefix_complete_component_reflect trace layer
      ((trace.exactLayerLineEquiv layer).symm first) ((trace.exactLayerLineEquiv layer).symm second)
    simpa only [Equiv.apply_symm_apply] using connected

/-- The collapse retains the actual owner of every original line. -/
theorem q1213_actual_component_collapse_owner
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) (line : source.ExactLayerLine layer) :
    q1213ActualComponentCollapse trace layer
      (target.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
        (trace.exactLayerLineEquiv layer line)) = source.exactLayerComponentOfLine layer line := by
  change source.exactLayerComponentOfLine layer
    ((trace.exactLayerLineEquiv layer).symm (trace.exactLayerLineEquiv layer line)) = _
  rw [Equiv.symm_apply_apply]

/-- Even empty-line components retain an actual target preimage. -/
theorem q1213_actual_component_collapse_surjective
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) :
    Function.Surjective (q1213ActualComponentCollapse trace layer) := by
  intro component
  refine Quotient.inductionOn component ?_
  intro line
  exact ⟨target.exactLayerComponentOfLine (AtomLayer.cast trace.bounds_eq layer)
    (trace.exactLayerLineEquiv layer line), q1213_actual_component_collapse_owner trace layer line⟩

end Boltzmann.HardSphere
