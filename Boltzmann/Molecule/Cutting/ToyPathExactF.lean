module

public import Boltzmann.Molecule.Cutting.ToyLayerChainRecollision
public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge

/-!
# Exact one-layer F-membership from an actual C-atom bond forest

Every exact cluster's recollision number is zero by its actual inclusion in
the supplied whole-atom bond forest and the existing one-layer carrier
equivalence. Its particle count is bounded by the original total line count.
An all-C molecule has no O-edge in the auxiliary deleted-cluster graph, and
each complete component has exactly one exact cluster.

The final result is the existing Definition-5.7 representative predicate.
Positive layer, single-layer bounds, actual component root coverage, the
whole-atom bond forest, and the literal scalar caps remain explicit inputs.
No replacement certificate or physical realization is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

/-- The actual auxiliary graph has O-atoms as its edges; an all-C source
has no such edge. Original complete clusters still serve as vertices. -/
theorem toy_definition57_auxiliary_forest_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.incidence.IsCMolecule) :
    Definition57ExactClusterGraphIsForest M := by
  let graph := M.data.incidence.deletedClusterGraph M.wellFormed.atomsHaveTwoBottomPorts
  have noO (atom : M.data.incidence.OAtom) : False := by
    have h := atom.2
    rw [hC atom.1] at h
    contradiction
  apply graph.isForest_of_accountingCertificate
  exact
    { edgeVertex := fun edge => (noO edge).elim
      componentRoot := graph.componentRepresentative
      edgeVertex_injective := fun edge => (noO edge).elim
      componentRoot_component := by
        intro component
        exact Quotient.out_eq component
      edgeVertex_ne_componentRoot := fun edge => (noO edge).elim }

/-- The canonical one-layer cluster equivalence transports the zero rank
proved individually for every actual layer cluster, including empty lines. -/
theorem toy_definition57_recollision_zero_of_singleLayer_forest
    (M : LabeledMolecule) {ell : ℕ}
    (hsingle : Definition57IsSingleLayerAt ell M)
    (hC : M.data.incidence.IsCMolecule)
    (orientation : M.data.incidence.BondOrientationWellFormed)
    (hforest : (M.data.incidence.inducedBondMultigraph orientation
      M.data.incidence.atomFinset).IsForest)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster = 0 := by
  rw [(definition57320CanonicalCarrierBridge hsingle).clusterRecollisionNumber_map]
  apply M.data.toy_exactLayerCluster_recollision_zero_of_layer_forest
    M.wellFormed hC orientation
  rwa [definition57320_atomsAt_top_eq_atomFinset hsingle]

/-- Exact Definition-5.7 F-membership under the original component-root
condition and literal caps. The component cap is strict, while the total
particle cap is non-strict. Both use the same supplied `Lambda`. -/
theorem toy_definition57_exactF_of_singleLayer_forest
    (parameters : Definition57Parameters) (M : LabeledMolecule) {ell : ℕ}
    (hell : 1 ≤ ell) (hsingle : Definition57IsSingleLayerAt ell M)
    (hC : M.data.incidence.IsCMolecule)
    (orientation : M.data.incidence.BondOrientationWellFormed)
    (hforest : (M.data.incidence.inducedBondMultigraph orientation
      M.data.incidence.atomFinset).IsForest)
    (hroots : ∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component)
    (hlinecap : M.data.incidence.lineCount ≤ parameters.Lambda)
    (hLambda : 1 < parameters.Lambda) :
    Definition57ExactIsFRepresentativeAtRoot parameters ell
      (M.labels.rootLabelSet M.data.layers) M := by
  constructor
  · refine ⟨hell, hsingle, rfl, hroots, ?_,
      toy_definition57_auxiliary_forest_of_isCMolecule M hC⟩
    intro cluster
    constructor
    · exact (definition57ExactClusterParticleNumber_le_lineCount M cluster).trans hlinecap
    · rw [toy_definition57_recollision_zero_of_singleLayer_forest
        M hsingle hC orientation hforest cluster]
      exact Nat.cast_nonneg parameters.Gamma
  · intro component
    rw [definition57ExactComponentClusterNumber_eq_one_of_isCMolecule M hC component]
    exact hLambda

end

end Boltzmann.HardSphere
