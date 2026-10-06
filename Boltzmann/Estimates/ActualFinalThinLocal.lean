module

public import Boltzmann.Estimates.ActualCompletedLayerCaps
public import Boltzmann.Estimates.ActualPrefixTotalRankBudget
public import Boltzmann.Molecule.ActualThinComponentOwner
public import Boltzmann.Estimates.ActualCutCyclicClusterCriterion

/-!
# Actual local thin indices on the SAME completed finite-layer target

Definition 12.8 and Proposition 12.9, proof Parts 2--3, printed137--139.
The completed actual refinement supplies each requested final temporal cut's
component cap. The SAME cut then receives the existing pure Definition12.8
index, with at most Gamma+2 disjoint forest fibers and parent-compatible order.
Every positive fiber's component count is bounded by the ORIGINAL queried
physical layer's rho, through the same arbitrary-prefix total-rank budget.
The original-source consumer constructs the target only once, retaining its
literal completed factorization, original sum-rho budget, fullness and labels.
The SAME chosen indices also retain their actual zero/positive-cluster criterion.

These are local laws on each actual cut, not global raw atom-fiber transport.
Empty cuts and isolated empty-edge components need no atom representative.
No target-F, thin assignment or final component cap is supplied. The first
theorem consumes a completed trace; the actual-source theorem constructs it.
Original zero component counts, root and line exceptions,
global thin ordering and the error top-layer scope remain
separate. No ambient-survivor deletion or `def128Reaches` is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private theorem c2654_localThin (cut : LabeledMolecule) (gamma : ℕ) (R : ℤ)
    (cap : ∀ component : cut.data.incidence.MoleculeComponent,
      cut.data.incidence.moleculeComponentRecollisionNumber
        cut.wellFormed.bondOrientation component ≤ (gamma : ℤ))
    (totalBudget : cut.data.incidence.recollisionNumber
      cut.wellFormed.bondOrientation Finset.univ ≤ R) :
    ∃ index : cut.data.incidence.Atom → ℕ,
      (∀ atom, index atom ≤ gamma + 1) ∧
      ((Finset.range (gamma + 2)).biUnion
        (fun k => Finset.univ.filter fun atom => index atom = k) = Finset.univ) ∧
      (∀ k k' : ℕ, k ≠ k' →
        Disjoint (Finset.univ.filter fun atom => index atom = k)
          (Finset.univ.filter fun atom => index atom = k')) ∧
      (∀ k : ℕ, cut.data.incidence.IsForestIn cut.wellFormed.bondOrientation
        (Finset.univ.filter fun atom => index atom = k)) ∧
      (∀ k : ℕ, 1 ≤ k →
        (cut.data.incidence.bondComponentNumber
          (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤ R) ∧
      (∀ first second : cut.data.incidence.Atom,
        cut.data.incidence.Parent first second → ¬ index first < index second) ∧
      (∀ atom, index atom = 0 ↔
        ¬ cut.data.incidence.IsCyclic cut.wellFormed.bondOrientation
          (cut.data.incidence.def128CompOf Finset.univ atom)) := by
  classical
  have rank := cut.wellFormed.def128_componentRank_le_of_componentCap gamma cap
  let index : cut.data.incidence.Atom → ℕ :=
    cut.data.incidence.def128ThinIndex cut.wellFormed.bondOrientation
      cut.wellFormed.parentAcyclic gamma rank
  have index_le (atom : cut.data.incidence.Atom) : index atom ≤ gamma + 1 :=
    cut.data.incidence.def128_thinIndex_le
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) atom
  refine ⟨index, index_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.eq_univ_iff_forall.mpr
    intro atom
    apply Finset.mem_biUnion.mpr
    refine ⟨index atom, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    apply Finset.mem_range.mpr
    have bound := index_le atom
    omega
  · intro k k' distinct
    apply Finset.disjoint_left.mpr
    intro atom first second
    exact distinct ((Finset.mem_filter.mp first).2.symm.trans
      (Finset.mem_filter.mp second).2)
  · intro k
    exact cut.data.incidence.def128_isForestIn_thinSet
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) k
  · intro k positive
    have thinCount := cut.data.incidence.def128_bondComponentNumber_thinSet_le
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank) positive
    have integralCount :
        (cut.data.incidence.bondComponentNumber
          (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
        (cut.data.incidence.cyclicComponentNumber cut.wellFormed.bondOrientation
          Finset.univ : ℤ) := by
      exact_mod_cast thinCount
    exact integralCount.trans
      ((cut.data.incidence.proposition129_cyclicComponentNumber_le_recollisionNumber
        cut.wellFormed.bondOrientation Finset.univ).trans totalBudget)
  · intro first second parent
    exact cut.data.incidence.def128_not_thinIndex_lt_of_parent
      (hacyclic := cut.wellFormed.parentAcyclic) (gamma := gamma) (hrank := rank)
      (Finset.mem_univ first) (Finset.mem_univ second) parent
  · intro atom
    simpa only [RawIncidence.def128ThinSet, Finset.mem_filter,
      Finset.mem_univ, true_and] using
      (cut.data.incidence.def128_mem_thinSet_zero
        (hacyclic := cut.wellFormed.parentAcyclic)
        (gamma := gamma) (hrank := rank) atom)

/-- The SAME final target of the actual completed nonrepeating layer blocks
receives local thin indices on every requested temporal cut. The original
auxiliary forests and cluster caps imply the required final component caps
internally; the literal finite forest partition and parent order are proved
by the existing Definition12.8 construction, not received as an interface.
The SAME index's positive component counts use the ORIGINAL queried-layer
rho via the proved arbitrary-prefix total budget, not an assumed target bound. -/
theorem actualCompletedOriginalLayers_exists_thinLocal
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layers : List (AtomLayer M.data.layers.bounds))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl layers)
    (nodup : layers.Nodup)
    (forests : ∀ layer ∈ layers,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (gamma : ℕ)
    (caps : ∀ layer ∈ layers, ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (gamma : ℤ)) :
    ∀ layer ∈ layers,
      let cut := N.layerCut (AtomLayer.cast trace.bounds_eq layer)
      ∃ index : cut.data.incidence.Atom → ℕ,
        (∀ atom, index atom ≤ gamma + 1) ∧
        ((Finset.range (gamma + 2)).biUnion
          (fun k => Finset.univ.filter fun atom => index atom = k) = Finset.univ) ∧
        (∀ k k' : ℕ, k ≠ k' →
          Disjoint (Finset.univ.filter fun atom => index atom = k)
            (Finset.univ.filter fun atom => index atom = k')) ∧
        (∀ k : ℕ, cut.data.incidence.IsForestIn cut.wellFormed.bondOrientation
          (Finset.univ.filter fun atom => index atom = k)) ∧
        (∀ k : ℕ, 1 ≤ k →
          (cut.data.incidence.bondComponentNumber
            (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ first second : cut.data.incidence.Atom,
          cut.data.incidence.Parent first second → ¬ index first < index second) ∧
        (∀ atom, index atom = 0 ↔
          ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
              (AtomLayer.cast trace.bounds_eq layer)
              ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
                (cut.data.incidence.moleculeComponentOfAtom
                  cut.wellFormed.atomsHaveTwoBottomPorts atom)),
            0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
              (AtomLayer.cast trace.bounds_eq layer) cluster) := by
  have finalCaps := actualCompletedOriginalLayers_componentRecollision_le
    M N trace layers completed nodup forests (gamma : ℤ) (Int.natCast_nonneg _) caps
  intro layer present
  have totalBudget := layerCut_recollisionNumber_univ_le_original_of_actualPrefix
    M N trace layer (forests layer present)
  obtain ⟨index, bound, cover, disjoint, forest, count, order, zero⟩ :=
    c2654_localThin (N.layerCut (AtomLayer.cast trace.bounds_eq layer))
    gamma (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
      (M.data.layers.atomsAt layer)) (finalCaps layer present) totalBudget
  refine ⟨index, bound, cover, disjoint, forest, count, order, ?_⟩
  intro atom
  have actualZero := zero atom
  rw [(N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms
    atom] at actualZero
  have criterion := layerCut_component_isCyclic_iff_positive_exactCluster
    N (AtomLayer.cast trace.bounds_eq layer)
    (trace.exactLayerClusterGraphIsForest_target layer (forests layer present))
    ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
      ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts atom))
  rw [Equiv.apply_symm_apply] at criterion
  exact actualZero.trans (not_congr criterion)

/-- Construct one actual finite-layer refinement of the ORIGINAL full regular
physical source and place the local thin forest partitions on that SAME N.
Retain the original sum-rho deletion budget, actual completed blocks, fullness
and unchanged labels. No successful trace, final cap, target-F, thin assignment
or local forest/order/count certificate is an input. Positive thin counts are
bounded by their ORIGINAL queried-layer rho on the SAME returned indices. -/
theorem exists_actualFiniteLayerRefinement_thinLocal_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (full : M.data.IsFull) (layers : List (AtomLayer M.data.layers.bounds))
    (nodup : layers.Nodup) :
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl layers ∧ N.data.IsFull ∧
      (trace.stepCount : ℤ) ≤
        (layers.map fun layer => M.data.incidence.recollisionNumber
          M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).sum ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      ∀ layer ∈ layers,
        let cut := N.layerCut (AtomLayer.cast trace.bounds_eq layer)
        ∃ index : cut.data.incidence.Atom → ℕ,
          (∀ atom, index atom ≤ parameters.recollisionCap + 1) ∧
          ((Finset.range (parameters.recollisionCap + 2)).biUnion
            (fun k => Finset.univ.filter fun atom => index atom = k) = Finset.univ) ∧
          (∀ k k' : ℕ, k ≠ k' →
            Disjoint (Finset.univ.filter fun atom => index atom = k)
              (Finset.univ.filter fun atom => index atom = k')) ∧
          (∀ k : ℕ, cut.data.incidence.IsForestIn cut.wellFormed.bondOrientation
            (Finset.univ.filter fun atom => index atom = k)) ∧
          (∀ k : ℕ, 1 ≤ k →
            (cut.data.incidence.bondComponentNumber
              (Finset.univ.filter fun atom => index atom = k) : ℤ) ≤
                M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                  (M.data.layers.atomsAt layer)) ∧
          (∀ first second : cut.data.incidence.Atom,
            cut.data.incidence.Parent first second → ¬ index first < index second) ∧
          (∀ atom, index atom = 0 ↔
            ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                (AtomLayer.cast trace.bounds_eq layer)
                ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
                  (cut.data.incidence.moleculeComponentOfAtom
                    cut.wellFormed.atomsHaveTwoBottomPorts atom)),
              0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                (AtomLayer.cast trace.bounds_eq layer) cluster) := by
  obtain ⟨N, trace, completed, targetFull, count, labels, caps⟩ :=
    exists_actualFiniteLayerRefinement_componentRecollision_le_of_exactF
      M member full layers nodup
  refine ⟨N, trace, completed, targetFull, count, labels, ?_⟩
  intro layer present
  have sourceForest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    member.2.2.2.2.2.1.1 layer
  have totalBudget := layerCut_recollisionNumber_univ_le_original_of_actualPrefix
    M N trace layer sourceForest
  obtain ⟨index, bound, cover, disjoint, forest, count, order, zero⟩ :=
    c2654_localThin (N.layerCut (AtomLayer.cast trace.bounds_eq layer))
    parameters.recollisionCap
    (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
      (M.data.layers.atomsAt layer)) (caps layer present) totalBudget
  refine ⟨index, bound, cover, disjoint, forest, count, order, ?_⟩
  intro atom
  have actualZero := zero atom
  rw [(N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.def128CompOf_univ_eq_moleculeComponentAtoms
    atom] at actualZero
  have criterion := layerCut_component_isCyclic_iff_positive_exactCluster
    N (AtomLayer.cast trace.bounds_eq layer)
    (trace.exactLayerClusterGraphIsForest_target layer sourceForest)
    ((layerCutDefinition57ComponentEquiv N (AtomLayer.cast trace.bounds_eq layer)).symm
      ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts atom))
  rw [Equiv.apply_symm_apply] at criterion
  exact actualZero.trans (not_congr criterion)

end

end Boltzmann.HardSphere
