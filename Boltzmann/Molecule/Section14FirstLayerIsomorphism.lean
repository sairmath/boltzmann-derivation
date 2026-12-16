module

public import Boltzmann.Molecule.Section14FirstLayerNormalization

/-!
# The first-layer change preserves the original class relation

The actual rebase carries every original labeled isomorphism forward.
For molecules in the same single physical layer it also reflects that
relation: the original layer values are forced by their bounds and root
predicates. No end decoration or original identity is forgotten. These
maps are used to transport the actual leading-class sum through (14.2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

private theorem first_code (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) (line : M.data.incidence.Line) :
    FinishLayer.exactCode ((M.section14FirstLayer noLinks).data.layers.finishLayer line) =
      if M.data.layers.IsRootLine line then none else some 1 := by
  change FinishLayer.exactCode (if M.data.layers.IsRootLine line then
    FinishLayer.rootSentinel else .physical _) = _
  split_ifs <;> rfl

private theorem single_layer_value {bounds : LayerBounds} (single : bounds.ellLo = bounds.ellHi)
    (layer : AtomLayer bounds) : layer.val = bounds.ellLo := by
  have lower := layer.lower_le
  have upper := layer.le_upper
  omega

private theorem single_code (M : LabeledMolecule)
    (single : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (line : M.data.incidence.Line) :
    FinishLayer.exactCode (M.data.layers.finishLayer line) =
      if M.data.layers.IsRootLine line then none else some M.data.layers.bounds.ellLo := by
  cases form : M.data.layers.finishLayer line with
  | physical layer =>
    have notRoot : ¬ M.data.layers.IsRootLine line := by
      unfold LayerData.IsRootLine
      rw [form]
      intro impossible
      cases impossible
    rw [ite_eq_right notRoot]
    exact congrArg some (single_layer_value single layer)
  | rootSentinel =>
    have root : M.data.layers.IsRootLine line := form
    rw [ite_eq_left root]
    rfl

/-- An original labeled isomorphism induces an isomorphism of the actual
first-layer molecules with precisely the same five carrier maps. -/
def LabeledMoleculeIso.section14FirstLayer {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceLinks : source.data.incidence.linkCount = 0)
    (targetLinks : target.data.incidence.linkCount = 0) :
    LabeledMoleculeIso (source.section14FirstLayer sourceLinks) (target.section14FirstLayer targetLinks) where
  dataIso :=
    { incidenceIso := iso.dataIso.incidenceIso
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := by
        intro line
        exact (first_code target targetLinks _).trans
          ((if_congr (iso.dataIso.isRootLine_iff line) rfl rfl).trans (first_code source sourceLinks line).symm)
      linkEnds_map := iso.dataIso.linkEnds_map }
  rootLabel_map := fun line root => iso.rootLabel_map line
    ((source.section14FirstLayer_isRoot_iff sourceLinks line).mp root)

/-- At the same original single-layer bounds, an isomorphism after rebase
recovers an original Definition 3.3 isomorphism. This prevents the first-layer
change from collapsing original quotient summands. -/
def LabeledMoleculeIso.section14FromFirstLayer {source target : LabeledMolecule}
    (sourceLinks : source.data.incidence.linkCount = 0)
    (targetLinks : target.data.incidence.linkCount = 0)
    (sourceSingle : source.data.layers.bounds.ellLo = source.data.layers.bounds.ellHi)
    (targetSingle : target.data.layers.bounds.ellLo = target.data.layers.bounds.ellHi)
    (bounds : source.data.layers.bounds = target.data.layers.bounds)
    (iso : LabeledMoleculeIso (source.section14FirstLayer sourceLinks)
      (target.section14FirstLayer targetLinks)) : LabeledMoleculeIso source target where
  dataIso :=
    { incidenceIso := iso.dataIso.incidenceIso
      bounds_eq := bounds
      atomLayer_map := by
        intro atom
        rw [single_layer_value targetSingle, single_layer_value sourceSingle,
          congrArg LayerBounds.ellLo bounds]
      startLayer_map := by
        intro line
        rw [single_layer_value targetSingle, single_layer_value sourceSingle,
          congrArg LayerBounds.ellLo bounds]
      finishLayer_map := by
        intro line
        have roots : target.data.layers.IsRootLine (iso.dataIso.incidenceIso.lineEquiv line) ↔
            source.data.layers.IsRootLine line :=
          (target.section14FirstLayer_isRoot_iff targetLinks _).symm.trans
            ((iso.dataIso.isRootLine_iff line).trans (source.section14FirstLayer_isRoot_iff sourceLinks line))
        exact (single_code target targetSingle _).trans
          ((if_congr roots rfl (congrArg some (congrArg LayerBounds.ellLo bounds).symm)).trans
            (single_code source sourceSingle line).symm)
      linkEnds_map := iso.dataIso.linkEnds_map }
  rootLabel_map := fun line root => iso.rootLabel_map line
    ((source.section14FirstLayer_isRoot_iff sourceLinks line).mpr root)

end
end Boltzmann.Molecule
