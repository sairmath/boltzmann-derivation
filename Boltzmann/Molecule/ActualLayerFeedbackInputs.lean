module

public import Boltzmann.Molecule.LayerCutAuxiliaryGraph
public import Boltzmann.Molecule.LayerCutClusterRecollision

/-!
# Original layer hypotheses for the actual feedback construction

Locked arXiv:2408.07818v3, printed93, Proposition9.8 Part4.
The temporal piece is the existing actual layerCutMoleculeData, with its
constructed well-formedness and unchanged original physical layer number.
The hypotheses for the single-layer feedback construction are derived from
the ORIGINAL layer's auxiliary forest and per-cluster recollision bounds.

The complete exact cluster equivalence transports every cluster, including
atom-free classes. Its proved multigraph isomorphism preserves the integer
recollision number. Summing through that equivalence preserves the exact
total removal budget; no representative qualification, omitted cluster,
target forest assumption or arbitrary recollision constant is introduced.

This is the structural input transport used by the Section9 argument, not
a new definition or proof of the temporal cut. It does not choose ordered
branch presentations, assert velocity transport, assemble clocks across
layers, or conclude full Proposition9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLayerFeedbackInputs

open Classical
open scoped BigOperators

noncomputable section

/-- The actual temporal cut inherits the original single-layer feedback
inputs, with equality of the COMPLETE integer recollision budget. Every
target property is derived from the original data and original hypotheses. -/
theorem actual_layer_feedback_inputs
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (auxiliaryForest : data.ExactLayerClusterGraphIsForest wellFormed layer)
    (rho : ℕ)
    (rankBound : ∀ cluster : data.ExactLayerCluster layer,
      data.exactLayerClusterRecollisionNumber wellFormed layer cluster ≤ (rho : ℤ)) :
    let output := data.layerCutMoleculeData wellFormed layer
    let outputWellFormed := data.layerCutMoleculeData_wellFormed wellFormed layer
    let soleLayer := data.layerCutSoleLayer layer
    output.WellFormed ∧
      (∀ atom : output.incidence.Atom, output.layers.atomLayer atom = soleLayer) ∧
      output.ExactLayerClusterGraphIsForest outputWellFormed soleLayer ∧
      (∀ cluster : output.ExactLayerCluster soleLayer,
        output.exactLayerClusterRecollisionNumber outputWellFormed soleLayer cluster ≤
          (rho : ℤ)) ∧
      (∑ cluster : output.ExactLayerCluster soleLayer,
        output.exactLayerClusterRecollisionNumber outputWellFormed soleLayer cluster) =
        ∑ cluster : data.ExactLayerCluster layer,
          data.exactLayerClusterRecollisionNumber wellFormed layer cluster := by
  dsimp only
  refine ⟨data.layerCutMoleculeData_wellFormed wellFormed layer, ?_,
    (data.layerCutExactClusterGraphForest_iff wellFormed layer).mp auxiliaryForest, ?_, ?_⟩
  · intro atom
    rfl
  · intro cluster
    obtain ⟨original, rfl⟩ :=
      (data.layerCutExactClusterEquiv wellFormed layer).surjective cluster
    rw [← data.layerCutExactClusterRecollisionNumber_map wellFormed layer original]
    exact rankBound original
  · refine (Fintype.sum_equiv (data.layerCutExactClusterEquiv wellFormed layer) _ _ ?_).symm
    intro cluster
    exact data.layerCutExactClusterRecollisionNumber_map wellFormed layer cluster

end

end Boltzmann.Molecule.ActualLayerFeedbackInputs
