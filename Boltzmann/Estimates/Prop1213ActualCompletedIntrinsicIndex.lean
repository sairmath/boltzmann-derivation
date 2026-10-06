module

public import Boltzmann.Estimates.Prop1213ActualIntrinsicThinCount

/-!
# Canonical local thin indices with both current and original budgets

On the same completed actual deletion target, construct each selected
cut's Definition 12.8 index once. Retain its intrinsic current physical
rho bound before applying the original queried-layer budget. The same
index also retains its forest, order and actual zero/cluster criterion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.ActualLayerThinFiberTransport

/-- Completed actual selected layers admit one canonical index with both
current-target and original-source positive-fiber component budgets. -/
theorem q1213_actual_completed_layers_intrinsic_indices
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layers : List (AtomLayer M.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers) (nodup : layers.Nodup)
    (forests : ∀ layer ∈ layers, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ)
    (caps : ∀ layer ∈ layers, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (gamma : ℤ)) :
    ∀ layer ∈ layers,
      let target := AtomLayer.cast trace.bounds_eq layer
      let cut := N.layerCut target
      ∃ index : cut.data.incidence.Atom → ℕ,
        (∀ atom, index atom ≤ gamma + 1) ∧
        (∀ k : ℕ, cut.data.incidence.IsForestIn cut.wellFormed.bondOrientation
          (Finset.univ.filter fun atom => index atom = k)) ∧
        (∀ k : ℕ, 1 ≤ k →
          (cut.data.incidence.bondComponentNumber (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
            N.data.incidence.recollisionNumber N.wellFormed.bondOrientation (N.data.layers.atomsAt target) ∧
          (cut.data.incidence.bondComponentNumber (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
            M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)) ∧
        (∀ first second : cut.data.incidence.Atom,
          cut.data.incidence.Parent first second → ¬ index first < index second) ∧
        (∀ atom, index atom = 0 ↔
          ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent target
              ((layerCutDefinition57ComponentEquiv N target).symm
                (cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts atom)),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed target cluster) := by
  have finalCaps := actualCompletedOriginalLayers_componentRecollision_le M N trace layers completed nodup
    forests (gamma : ℤ) (Int.natCast_nonneg _) caps
  intro layer present target cut
  have cutCap := finalCaps layer present
  let rank := cut.wellFormed.def128_componentRank_le_of_componentCap gamma cutCap
  let index := cut.data.incidence.def128ThinIndex cut.wellFormed.bondOrientation cut.wellFormed.parentAcyclic gamma rank
  refine ⟨index, ?_, ?_, ?_, ?_, ?_⟩
  · intro atom
    exact cut.data.incidence.def128_thinIndex_le
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) atom
  · intro k
    exact cut.data.incidence.def128_isForestIn_thinSet
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) k
  · intro k positive
    have count := cut.data.incidence.def128_bondComponentNumber_thinSet_le
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) positive
    have integral : (cut.data.incidence.bondComponentNumber (Finset.univ.filter fun a => index a = k) : ℤ) ≤
        (cut.data.incidence.cyclicComponentNumber cut.wellFormed.bondOrientation Finset.univ : ℤ) := by
      exact_mod_cast count
    have current := integral.trans
      (cut.data.incidence.proposition129_cyclicComponentNumber_le_recollisionNumber cut.wellFormed.bondOrientation Finset.univ)
    exact ⟨current.trans_eq (q1213_actual_layer_cut_recollision_eq N.data N.wellFormed target),
      current.trans (layerCut_recollisionNumber_univ_le_original_of_actualPrefix M N trace layer (forests layer present))⟩
  · intro first second parent
    exact cut.data.incidence.def128_not_thinIndex_lt_of_parent
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank)
      (Finset.mem_univ first) (Finset.mem_univ second) parent
  · intro atom
    have zero : index atom = 0 ↔ ¬ cut.data.incidence.IsCyclic cut.wellFormed.bondOrientation
        (cut.data.incidence.def128CompOf Finset.univ atom) := by
      simpa only [RawIncidence.def128ThinSet, Finset.mem_filter, Finset.mem_univ, true_and] using
        (cut.data.incidence.def128_mem_thinSet_zero
          (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) atom)
    rw [cut.wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms atom] at zero
    have criterion := layerCut_component_isCyclic_iff_positive_exactCluster N target
      (trace.exactLayerClusterGraphIsForest_target layer (forests layer present))
      ((layerCutDefinition57ComponentEquiv N target).symm
        (cut.data.incidence.moleculeComponentOfAtom cut.wellFormed.atomsHaveTwoBottomPorts atom))
    rw [Equiv.apply_symm_apply] at criterion
    exact zero.trans (not_congr criterion)

end Boltzmann.HardSphere
