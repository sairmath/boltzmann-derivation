module

public import Boltzmann.Estimates.Prop97ActualRecLargeUpperRefinement
public import Boltzmann.Estimates.ActualCutCyclicClusterCriterion
public import Boltzmann.Molecule.ActualLayerThinFiberTransport

/-!
# Genuine cyclic seeds on the SAME recLarge upper-only target

Index by every ORIGINAL positive-rank exact cluster. Its actual prefix
cluster map and complete-component owner supply a real cyclic subset of
the SAME final physical layer. Decode its actual temporal cut atoms, with
the exact induced rank identity. Distinct cluster indices may have the same
complete owner; no spurious injectivity or component-count lower bound is
asserted. This is the seed family required by the marked-cut execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The real cyclic complete owner of one original positive exact cluster,
on the actual prefix target's original raw atom carrier. -/
def q97ActualRecLargeCyclicSeed (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (cluster : M.data.ExactLayerCluster one) : Finset N.data.incidence.Atom :=
  let targetLayer := AtomLayer.cast trace.bounds_eq one
  let targetCluster := trace.exactLayerClusterEquiv one cluster
  let owner := N.data.exactLayerClusterToComponent targetLayer targetCluster
  let cut := N.layerCut targetLayer
  (cut.data.incidence.moleculeComponentAtoms
    (layerCutDefinition57ComponentEquiv N targetLayer owner)).image
      (fun atom => ((N.data.layerCutAtomEquivIdentity targetLayer).symm atom).val)

private theorem decoded_cut_cyclic (N : LabeledMolecule)
    (layer : AtomLayer N.data.layers.bounds)
    (B : Finset (N.layerCut layer).data.incidence.Atom)
    (cyclic : (N.layerCut layer).data.incidence.IsCyclic
      (N.layerCut layer).wellFormed.bondOrientation B) :
    N.data.incidence.IsCyclic N.wellFormed.bondOrientation
      (B.image fun atom => ((N.data.layerCutAtomEquivIdentity layer).symm atom).val) := by
  let cutB : Finset (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom := B
  let index : (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ :=
    fun atom => if atom ∈ cutB then 0 else 1
  have fiber : (Finset.univ.filter fun atom => index atom = 0) = cutB := by
    ext atom
    constructor
    · intro member
      have zero : index atom = 0 := (Finset.mem_filter.mp member).2
      by_contra absent
      have impossible : (1 : ℕ) = 0 := by simpa only [index, ite_eq_right absent] using zero
      exact Nat.one_ne_zero impossible
    · intro member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [index, ite_eq_left member]⟩
  have named : namedThinFiber N.data N.wellFormed layer index 0 =
      cutB.image (fun atom => ((N.data.layerCutAtomEquivIdentity layer).symm atom).val) := by
    unfold namedThinFiber
    exact congrArg
      (fun C : Finset (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom =>
        C.image (fun atom => ((N.data.layerCutAtomEquivIdentity layer).symm atom).val)) fiber
  have rank := layerCutThinFiber_recollisionNumber_eq N.data N.wellFormed layer index 0
  rw [named, fiber] at rank
  change 0 < N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
    (cutB.image (fun atom => ((N.data.layerCutAtomEquivIdentity layer).symm atom).val))
  rw [rank]
  exact cyclic

/-- Every positive ORIGINAL exact cluster produces a genuine cyclic seed
in the SAME final physical layer, uniformly without a physical point or a
new refinement/selector. Original auxiliary forest is transported internally. -/
theorem q97_actual_recLarge_cyclic_seed_source
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (one : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed one) :
    ∀ cluster : M.data.ExactLayerCluster one,
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed one cluster →
      q97ActualRecLargeCyclicSeed M N trace one cluster ⊆
        N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq one) ∧
      N.data.incidence.IsCyclic N.wellFormed.bondOrientation
        (q97ActualRecLargeCyclicSeed M N trace one cluster) := by
  intro cluster positive
  let targetLayer := AtomLayer.cast trace.bounds_eq one
  let targetCluster := trace.exactLayerClusterEquiv one cluster
  let owner := N.data.exactLayerClusterToComponent targetLayer targetCluster
  let B := (N.layerCut targetLayer).data.incidence.moleculeComponentAtoms
    (layerCutDefinition57ComponentEquiv N targetLayer owner)
  have targetPositive : 0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
      targetLayer targetCluster := by
    rw [trace.exactLayerClusterRecollisionNumber_map_any one cluster]
    exact positive
  have cyclic : (N.layerCut targetLayer).data.incidence.IsCyclic
      (N.layerCut targetLayer).wellFormed.bondOrientation B :=
    (layerCut_component_isCyclic_iff_positive_exactCluster N targetLayer
      (trace.exactLayerClusterGraphIsForest_target one forest) owner).mpr
      ⟨targetCluster, (N.data.mem_exactLayerClustersInComponent targetLayer owner targetCluster).mpr rfl,
        targetPositive⟩
  constructor
  · intro atom member
    obtain ⟨native, _nativeMember, same⟩ := Finset.mem_image.mp member
    rw [← same]
    exact ((N.data.layerCutAtomEquivIdentity targetLayer).symm native).property
  · exact decoded_cut_cyclic N targetLayer B cyclic

end
end Boltzmann.HardSphere
