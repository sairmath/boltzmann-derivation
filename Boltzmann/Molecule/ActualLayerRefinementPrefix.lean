module

public import Boltzmann.Molecule.ODeletionExactLayerSeparation
public import Boltzmann.Molecule.ODeletionExactLayerAuxiliaryGraph
public import Boltzmann.Molecule.ActualODeletionPrefix

/-!
# A terminating actual deletion prefix for Definition 12.8(1)

At each current molecule, choose two distinct positive-recollision clusters
in one complete component of the SAME physical layer, if they exist. The
source auxiliary forest supplies a literal O-site whose actual canonical
replacement-edge deletion separates that pair. Fullness and forest status
are proved for the next molecule. The total number of O-atoms strictly
decreases, so this procedure reaches a layer whose complete components
contain at most one positive-recollision cluster.

The prefix records only such separating deletions, not all-O normalization.
The ranks in its step criterion and terminal conclusion belong to the
THEN-CURRENT actual molecule. Rank preservation back to original clusters,
the original-rank bound on the number of steps, thin layers, and the other
clauses of Proposition 12.9 are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
attribute [local instance] Classical.propDecidable

namespace ODeletionPrefix

/-- Every step is an actual deletion in the same transported physical
layer, separating two then-current distinct positive-rank cluster owners
which belonged to one complete layer component before that deletion.
The empty prefix is allowed; this predicate does not assert all-C output. -/
def IsExactLayerRefining {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (layer : AtomLayer source.layers.bounds) : Prop :=
  match trace with
  | .done _ _ => True
  | @ODeletionPrefix.step _ middle _ first rest =>
      source.layers.atomLayer first.site.atom = layer ∧
        (∃ p q : source.ExactLayerLine layer,
          0 < source.exactLayerClusterRecollisionNumber first.sourceWellFormed layer
            (source.exactLayerClusterOfLine layer p) ∧
          0 < source.exactLayerClusterRecollisionNumber first.sourceWellFormed layer
            (source.exactLayerClusterOfLine layer q) ∧
          source.exactLayerClusterOfLine layer p ≠
            source.exactLayerClusterOfLine layer q ∧
          source.ExactSameLayerComponent layer p q ∧
          ¬ middle.ExactSameLayerComponent (AtomLayer.cast first.bounds_eq layer)
            (first.exactLayerLineEquiv layer p)
            (first.exactLayerLineEquiv layer q)) ∧
        rest.IsExactLayerRefining (AtomLayer.cast first.bounds_eq layer)

end ODeletionPrefix

namespace MoleculeData

/-- Definition 12.8(1)'s terminating actual separating-deletion process.
The source is full and well formed and its physical-layer auxiliary graph
is a forest. The actual prefix, its final molecule and bounds equality are
constructed. Every deletion satisfies the stated cyclic-pair criterion,
and the terminal physical layer has at most one positive-rank cluster in
each complete component, including components represented by empty lines.
There is no supplied deletion sequence, target correspondence, target
forest, terminal condition, or all-C requirement. -/
theorem exists_actualExactLayerRefiningPrefix
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (forest : data.ExactLayerClusterGraphIsForest wf layer) :
    ∃ target : MoleculeData, ∃ trace : ODeletionPrefix data target,
      ∃ bounds : data.layers.bounds = target.layers.bounds,
        trace.IsExactLayerRefining layer ∧ target.IsFull ∧
        target.ExactLayerClusterGraphIsForest trace.target_wellFormed
          (AtomLayer.cast bounds layer) ∧
        ∀ p q : target.ExactLayerLine (AtomLayer.cast bounds layer),
          0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
            (AtomLayer.cast bounds layer)
            (target.exactLayerClusterOfLine (AtomLayer.cast bounds layer) p) →
          0 < target.exactLayerClusterRecollisionNumber trace.target_wellFormed
            (AtomLayer.cast bounds layer)
            (target.exactLayerClusterOfLine (AtomLayer.cast bounds layer) q) →
          target.ExactSameLayerComponent (AtomLayer.cast bounds layer) p q →
          target.exactLayerClusterOfLine (AtomLayer.cast bounds layer) p =
            target.exactLayerClusterOfLine (AtomLayer.cast bounds layer) q := by
  by_cases terminal : ∀ p q : data.ExactLayerLine layer,
      0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer p) →
      0 < data.exactLayerClusterRecollisionNumber wf layer
        (data.exactLayerClusterOfLine layer q) →
      data.ExactSameLayerComponent layer p q →
      data.exactLayerClusterOfLine layer p = data.exactLayerClusterOfLine layer q
  · exact ⟨data, .done data wf, rfl, trivial, full, forest, terminal⟩
  · push Not at terminal
    obtain ⟨p, q, pPositive, qPositive, connected, distinct⟩ := terminal
    obtain ⟨omitted, siteAtom, separates⟩ :=
      data.exists_canonicalODeletion_separating_exactLayerLines
        wf full layer forest p q distinct connected
    let site := oDeletionSiteOfOAtom data wf omitted.val
    let result := canonicalODeletionAtSiteResult data site wf
      (oDeletionSiteOfOAtom_spliceAdmissible_of_full data wf full omitted.val)
    have siteInLayer : data.layers.atomLayer result.deletion.site.atom = layer := by
      rw [siteAtom]
      exact omitted.property
    have nextForest := result.deletion.exactLayerClusterGraphIsForest_target
      layer siteInLayer forest
    obtain ⟨target, rest, restBounds, restRefines, targetFull, targetForest, targetTerminal⟩ :=
      exists_actualExactLayerRefiningPrefix result.target result.deletion.targetWellFormed
        (result.deletion.target_isFull full)
        (AtomLayer.cast result.deletion.bounds_eq layer) nextForest
    have sameLayer :
        AtomLayer.cast restBounds (AtomLayer.cast result.deletion.bounds_eq layer) =
          AtomLayer.cast (result.deletion.bounds_eq.trans restBounds) layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    refine ⟨target, .step result.deletion rest,
      result.deletion.bounds_eq.trans restBounds, ?_, targetFull, ?_, ?_⟩
    · exact ⟨siteInLayer, ⟨p, q, pPositive, qPositive, distinct, connected, separates⟩,
        restRefines⟩
    · simpa only [sameLayer] using targetForest
    · exact sameLayer ▸ targetTerminal
termination_by Fintype.card data.incidence.OAtom
decreasing_by
  exact result.deletion.card_targetOAtom_lt_source

end MoleculeData

end

end Boltzmann.Molecule
