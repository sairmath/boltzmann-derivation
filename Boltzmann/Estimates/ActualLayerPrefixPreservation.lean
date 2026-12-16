module

public import Boltzmann.Molecule.ActualOffLayerAuxiliary
public import Boltzmann.Estimates.ActualRefiningPrefixCount
public import Boltzmann.Molecule.ActualOperationStaged

/-!
# Actual prefix forest preservation and exact concatenation length

Definition 12.8 and Proposition 12.9, complete proof Parts 1--3,
printed pages 137--139 of arXiv:2408.07818v3. Successive refinements of
different original physical layers must retain the auxiliary-forest
input for each next layer and add their literal deletion counts.

Every actual deletion preserves the queried auxiliary forest: in the
queried layer it erases its actual O edge, and outside that layer its
actual auxiliary graph is isomorphic. Induction uses the SAME existing
ODeletionPrefix and its original bounds casts. A second structural
induction counts the EXISTING staged-operation append, not a new trace.

These are inputs for a future finite ORIGINAL-layer list consumer, not
that consumer, the original sum-R estimate, thin layers, or P12.9 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

/-- An arbitrary actual deletion prefix preserves an original queried
physical layer's auxiliary forest. Each step's in-layer or off-layer case
is derived internally; no refinement, current-site or target-forest premise
is supplied. The only forest input is the ORIGINAL source-layer forest. -/
theorem exactLayerClusterGraphIsForest_target
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds),
      source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer →
      target.ExactLayerClusterGraphIsForest trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) := by
  classical
  induction trace with
  | done _ _ =>
      intro layer forest
      exact forest
  | @step source middle target first rest ih =>
      intro layer forest
      have next : middle.ExactLayerClusterGraphIsForest first.targetWellFormed
          (AtomLayer.cast first.bounds_eq layer) := by
        by_cases siteInLayer : source.layers.atomLayer first.site.atom = layer
        · exact first.exactLayerClusterGraphIsForest_target layer siteInLayer forest
        · exact (first.exactLayerClusterGraphIsForest_iff_of_site_ne
            layer siteInLayer).mp forest
      have final := ih (AtomLayer.cast first.bounds_eq layer) next
      have sameLayer :
          AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
            AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      simpa only [sameLayer] using final

/-- If every original physical layer has its auxiliary forest, every
actual terminal physical layer has it. Read the queried terminal layer
back through the SAME bounds equality; no layer is removed or rounded. -/
theorem exactLayerClusterGraphIsForest_allLayers_target
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (forest : ∀ layer : AtomLayer source.layers.bounds,
      source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer) :
    ∀ layer : AtomLayer target.layers.bounds,
      target.ExactLayerClusterGraphIsForest trace.target_wellFormed layer := by
  intro layer
  let original := AtomLayer.cast trace.bounds_eq.symm layer
  have preserved := trace.exactLayerClusterGraphIsForest_target original (forest original)
  have sameLayer : AtomLayer.cast trace.bounds_eq original = layer := by
    apply Subtype.ext
    simp only [original, AtomLayer.val_cast]
  simpa only [sameLayer] using preserved

/-- The EXISTING staged-operation concatenation has exactly the sum of
the two existing literal step counts, including either empty prefix. -/
theorem stepCount_append
    {source middle : MoleculeData} (first : ODeletionPrefix source middle) :
    ∀ {target : MoleculeData} (second : ODeletionPrefix middle target),
      (ActualProfileCutTree.P818.ODeletionPrefixAppend.append first second).stepCount =
        first.stepCount + second.stepCount := by
  induction first with
  | done _ _ =>
      intro target second
      simp only [ActualProfileCutTree.P818.ODeletionPrefixAppend.append,
        stepCount, Nat.zero_add]
  | step _ rest ih =>
      intro target second
      change (ActualProfileCutTree.P818.ODeletionPrefixAppend.append rest second).stepCount + 1 =
        (rest.stepCount + 1) + second.stepCount
      rw [ih second]
      omega

end
end Boltzmann.Molecule.ODeletionPrefix
