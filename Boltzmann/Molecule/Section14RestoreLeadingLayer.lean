module

public import Boltzmann.Molecule.Section14FirstLayerLeadingClasses

/-!
# Restoring the original layer of an actual leading representative

The inverse of the paper's first-layer change restores only the original
single physical layer. All incidence, C/O kinds, end decorations and labels
remain literal. Full well-formedness and actual leading T membership are
proved, and normalization returns the original first-layer class. This
supplies surjectivity of the class reindexing needed in (14.2)-(14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

private def bounds (parameters : MoleculeData.Definition320TParameters) : LayerBounds :=
  ⟨parameters.ell, parameters.ell, le_rfl⟩

private def layers (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule) :
    LayerData M.data.incidence where
  bounds := bounds parameters
  atomLayer _ := (bounds parameters).bottom
  startLayer _ := (bounds parameters).bottom
  finishLayer line := if M.data.layers.IsRootLine line then .rootSentinel
    else .physical (bounds parameters).bottom

private def restoredData (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule) :
    MoleculeData where
  incidence := M.data.incidence
  layers := layers parameters M
  links := M.data.links

private theorem restoredWellFormed (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) : (restoredData parameters M).WellFormed where
  linePathWellFormed := M.wellFormed.linePathWellFormed
  atomsHaveTwoTopPorts := M.wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := M.wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := M.wellFormed.parentAcyclic
  layerWellFormed :=
    { parentLayersMonotone := by intro parent child related; exact le_rfl
      atomsWithinLifespans := by
        intro atom line onLine
        refine ⟨le_rfl, ?_⟩
        change (if M.data.layers.IsRootLine line then FinishLayer.rootSentinel
          else .physical (bounds parameters).bottom).Contains (bounds parameters).bottom
        split_ifs
        · trivial
        · exact le_rfl }
  initialLinkWellFormed :=
    { linkEnds_injective := M.wellFormed.initialLinkWellFormed.linkEnds_injective
      ellLo_eq_one := by intro link; exact Fin.elim0 (Fin.cast noLinks link.val)
      endpoints_start_at_one := by intro link; exact Fin.elim0 (Fin.cast noLinks link.val) }

/-- Restore the original single physical layer and retain all finite
identities, end decorations and labels of the first-layer molecule. -/
def LabeledMolecule.section14RestoreLeadingLayer (M : LabeledMolecule)
    (parameters : MoleculeData.Definition320TParameters) (noLinks : M.data.incidence.linkCount = 0) :
    LabeledMolecule where
  data := restoredData parameters M
  wellFormed := restoredWellFormed parameters M noLinks
  labels := M.labels

private theorem root_iff (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) (line : M.data.incidence.Line) :
    (M.section14RestoreLeadingLayer parameters noLinks).data.layers.IsRootLine line ↔
      M.data.layers.IsRootLine line := by
  change (if M.data.layers.IsRootLine line then FinishLayer.rootSentinel
    else .physical (bounds parameters).bottom) = .rootSentinel ↔ _
  by_cases root : M.data.layers.IsRootLine line <;> simp [root]

private theorem unique_root (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) (unique : MoleculeData.HasUniqueRootLabeledOne M) :
    MoleculeData.HasUniqueRootLabeledOne (M.section14RestoreLeadingLayer parameters noLinks) := by
  refine ⟨⟨M.section14RootLine unique, (root_iff parameters M noLinks _).mpr
    (M.section14RootLine_isRoot unique), ?_⟩, ?_⟩
  · intro line root
    exact (Classical.choose_spec unique.1).2 line ((root_iff parameters M noLinks line).mp root)
  · intro line root
    exact unique.2 line ((root_iff parameters M noLinks line).mp root)

private theorem root_line (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) (unique : MoleculeData.HasUniqueRootLabeledOne M) :
    (M.section14RestoreLeadingLayer parameters noLinks).section14RootLine
        (unique_root parameters M noLinks unique) = M.section14RootLine unique :=
  (Classical.choose_spec unique.1).2 _ ((root_iff parameters M noLinks _).mp
    ((M.section14RestoreLeadingLayer parameters noLinks).section14RootLine_isRoot _))

/-- A first-layer actual leading representative restores the literal
original leading T predicate at the original cutoff parameters. -/
theorem Section14ActualLeadingRepresentative.restoreLayer
    {parameters : MoleculeData.Definition320TParameters} {n : ℕ} {M : LabeledMolecule}
    (leading : Section14ActualLeadingRepresentative parameters.section14FirstLayer n M) :
    Section14ActualLeadingRepresentative parameters n
      (M.section14RestoreLeadingLayer parameters leading.exactT.2.2.1) := by
  let R := M.section14RestoreLeadingLayer parameters leading.exactT.2.2.1
  let unique := unique_root parameters M leading.exactT.2.2.1 leading.exactT.2.2.2.1
  have connected : ∀ line : R.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine R (R.section14RootLine unique) =
        HardSphere.definition57ExactComponentOfLine R line := by
    intro line
    change HardSphere.definition57ExactComponentOfLine M (R.section14RootLine unique) =
      HardSphere.definition57ExactComponentOfLine M line
    rw [root_line parameters M leading.exactT.2.2.1 leading.exactT.2.2.2.1]
    exact section14_exact_T_connected leading.exactT line
  refine
    { exactT := section14_tree_is_exact_T parameters R rfl rfl leading.exactT.2.2.1
        unique connected leading.rhoZero leading.particleCap
      rhoZero := leading.rhoZero
      particleCap := leading.particleCap
      atomCount := leading.atomCount
      hasAtom := leading.hasAtom
      fixedRootEnd := ?_ }
  intro edge
  change M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
    edge = (M.wellFormed.lineEndWellFormed.topEndOf (R.section14RootLine unique)).val
  rw [root_line parameters M leading.exactT.2.2.1 leading.exactT.2.2.2.1]
  exact leading.fixedRootEnd edge

private theorem first_code (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) (line : M.data.incidence.Line) :
    FinishLayer.exactCode ((M.section14FirstLayer noLinks).data.layers.finishLayer line) =
      if M.data.layers.IsRootLine line then none else some 1 := by
  change FinishLayer.exactCode (if M.data.layers.IsRootLine line then
    FinishLayer.rootSentinel else .physical _) = _
  split_ifs <;> rfl

private theorem layer_value (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1)
    (layer : AtomLayer M.data.layers.bounds) : layer.val = 1 := by
  have lo := layer.lower_le
  have hi := layer.le_upper
  omega

private theorem code_at_one (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1)
    (line : M.data.incidence.Line) :
    FinishLayer.exactCode (M.data.layers.finishLayer line) =
      if M.data.layers.IsRootLine line then none else some 1 := by
  cases form : M.data.layers.finishLayer line with
  | physical layer =>
    have notRoot : ¬ M.data.layers.IsRootLine line := by
      unfold LayerData.IsRootLine
      rw [form]
      intro impossible
      cases impossible
    rw [ite_eq_right notRoot]
    exact congrArg some (layer_value M lower upper layer)
  | rootSentinel =>
    have root : M.data.layers.IsRootLine line := form
    rw [ite_eq_left root]
    rfl

/-- Restore the original layer and normalize again: the original
first-layer class is recovered by the literal identity carrier maps. -/
def LabeledMolecule.section14RestoreLeadingLayer_firstLayerIso (M : LabeledMolecule)
    (parameters : MoleculeData.Definition320TParameters) (noLinks : M.data.incidence.linkCount = 0)
    (lower : M.data.layers.bounds.ellLo = 1) (upper : M.data.layers.bounds.ellHi = 1) :
    LabeledMoleculeIso ((M.section14RestoreLeadingLayer parameters noLinks).section14FirstLayer noLinks) M where
  dataIso :=
    { incidenceIso := RawIncidenceIso.refl M.data.incidence
      bounds_eq := (LayerBounds.ext' lower upper).symm
      atomLayer_map := fun atom => layer_value M lower upper (M.data.layers.atomLayer atom)
      startLayer_map := fun line => layer_value M lower upper (M.data.layers.startLayer line)
      finishLayer_map := by
        intro line
        exact (code_at_one M lower upper line).trans
          ((if_congr (root_iff parameters M noLinks line).symm rfl rfl).trans
            (first_code (M.section14RestoreLeadingLayer parameters noLinks) noLinks line).symm)
      linkEnds_map := by intro link; exact Fin.elim0 (Fin.cast noLinks link.val) }
  rootLabel_map := fun _ _ => rfl

end
end Boltzmann.Molecule
