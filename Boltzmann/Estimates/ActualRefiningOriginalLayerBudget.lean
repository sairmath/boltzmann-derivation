module

public import Boltzmann.Molecule.ActualOffLayerRecollision
public import Boltzmann.Estimates.ActualLayerPrefixPreservation

/-!
# Actual refining blocks keep the next ORIGINAL layer's budget

Definition 12.8 / Proposition 12.9, proof Parts 2--3, printed137--139.
Induct over the SAME actual one-layer refining prefix. Every site is in
its refined physical layer, so every other layer keeps its whole original
integer rho by the actual cut-graph equality. The two-block consumer then
adds the EXISTING append's exact step counts and rewrites the second
block's current-source budget to the ORIGINAL molecule's budget.

No target-rank, count, forest, fullness or source-family premise is added.
This is not the finite all-layer construction or the final sum-R endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

/-- A literal refining prefix in a different physical layer preserves
the queried layer's ORIGINAL integer recollision number. -/
theorem original_layer_recollisionNumber_eq_of_refining_ne
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (refined query : AtomLayer source.layers.bounds),
      trace.IsExactLayerRefining refined → refined ≠ query →
      target.incidence.recollisionNumber trace.target_wellFormed.bondOrientation
          (target.layers.atomsAt (AtomLayer.cast trace.bounds_eq query)) =
        source.incidence.recollisionNumber trace.source_wellFormed.bondOrientation
          (source.layers.atomsAt query) := by
  induction trace with
  | done _ _ =>
      intro refined query _ _
      rfl
  | @step source middle target first rest ih =>
      intro refined query refining distinct
      have outside : source.layers.atomLayer first.site.atom ≠ query :=
        fun equal => distinct (refining.1.symm.trans equal)
      have nextDistinct : AtomLayer.cast first.bounds_eq refined ≠
          AtomLayer.cast first.bounds_eq query := by
        intro equal
        apply distinct
        apply Subtype.ext
        simpa only [AtomLayer.val_cast] using congrArg Subtype.val equal
      have tail := ih (AtomLayer.cast first.bounds_eq refined)
        (AtomLayer.cast first.bounds_eq query) refining.2.2 nextDistinct
      have sameLayer : AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq query) =
          AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq query := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      calc
        _ = middle.incidence.recollisionNumber first.targetWellFormed.bondOrientation
            (middle.layers.atomsAt (AtomLayer.cast first.bounds_eq query)) := by
          simpa only [sameLayer] using tail
        _ = _ := first.original_layer_recollisionNumber_eq_of_site_not_mem query outside

/-- Two actual refinements in distinct ORIGINAL layers consume the sum
of those ORIGINAL integer budgets. The second budget is not a supplied
current-to-original rank equality, and the concatenation is the existing
literal staged-operation append, including either empty block. -/
theorem stepCount_append_le_two_original_layer_recollisions
    {source middle target : MoleculeData}
    (first : ODeletionPrefix source middle) (second : ODeletionPrefix middle target)
    (firstLayer secondLayer : AtomLayer source.layers.bounds)
    (firstRefines : first.IsExactLayerRefining firstLayer)
    (secondRefines : second.IsExactLayerRefining (AtomLayer.cast first.bounds_eq secondLayer))
    (distinct : firstLayer ≠ secondLayer) :
    ((ActualProfileCutTree.P818.ODeletionPrefixAppend.append first second).stepCount : ℤ) ≤
      source.incidence.recollisionNumber first.source_wellFormed.bondOrientation
          (source.layers.atomsAt firstLayer) +
        source.incidence.recollisionNumber first.source_wellFormed.bondOrientation
          (source.layers.atomsAt secondLayer) := by
  have firstBound := first.stepCount_le_original_layer_recollision firstLayer firstRefines
  have secondBound := second.stepCount_le_original_layer_recollision
    (AtomLayer.cast first.bounds_eq secondLayer) secondRefines
  have original := first.original_layer_recollisionNumber_eq_of_refining_ne
    firstLayer secondLayer firstRefines distinct
  have secondOriginal : (second.stepCount : ℤ) ≤
      source.incidence.recollisionNumber first.source_wellFormed.bondOrientation
        (source.layers.atomsAt secondLayer) := by
    exact secondBound.trans_eq original
  rw [stepCount_append, Nat.cast_add]
  exact add_le_add firstBound secondOriginal

end
end Boltzmann.Molecule.ODeletionPrefix
